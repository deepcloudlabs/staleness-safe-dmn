"""Executable traces for the use of the results in a cache (Sect. 6 of the paper and the supplement).

Each trace compares a naive rule with the rule of the paper and asserts both answers.
Boolean inputs are categorical atoms 0 and 1."""
import json
import random
from fractions import Fraction as F
from itertools import product
from math import inf

from core import Categorical, Diagram, Numeric, Rule, Table, atoms_of, compile_table
from drg import DRG

B01 = Categorical([0, 1], closed=True)
ANY, ZERO, ONE = 3, 1, 2


def table(n, rows, default=0, hit="U", dom=B01):
    return Table([f"x{i}" for i in range(n)], [dom] * n, [Rule(tuple(t), o) for t, o in rows], hit, default=default)


def rep(t, box):
    return t.eval_atoms([next(atoms_of(m)) for m in box])


LOG = []


def trace(name, **kv):
    LOG.append(dict(trace=name, **kv))
    print(f"{name:34}", ", ".join(f"{k}={v}" for k, v in kv.items()))


# ---- pull ---------------------------------------------------------------------------------------
def cached_value_outside():
    """The envelope excludes the cached value: the box is safe, but the cached outcome is not its outcome."""
    d = Numeric([1])
    t = Table(["x"], [d], [Rule((d.interval(1, inf),), 1)], default=0)
    box = (d.interval(1, 2),)
    assert compile_table(t).is_safe(box) and t.eval([0]) == 0 and rep(t, box) == 1
    trace("cached value outside its envelope", reuse_cached_outcome=0, outcome_of_the_box=1, truth=1)


def partial_refresh():
    """XOR, cached (0,0), box {1} x {0,1}: only b is essential."""
    t = table(2, [((ONE, ZERO), 1), ((ZERO, ONE), 1)])
    c = compile_table(t)
    box = (ONE, ANY)
    assert c.essential(box) == {1}
    for b in (0, 1):
        new = (box[0], 1 << b)
        assert c.is_safe(new) and t.eval([0, b]) != t.eval([1, b]) == rep(t, new)
    trace("refresh b, keep the old a", old_a_wrong_in="2 of 2", point_of_the_box_wrong_in="0 of 2")


def read_outside_envelope():
    """f = b for b in {0,1} and f = a for b = 2.  The envelope of b is {0,1}, but b = 2 is read."""
    d3 = Categorical([0, 1, 2], closed=True)
    t = Table("ab", [B01, d3], [Rule((ANY, 2), 1), Rule((ONE, 4), 1)], default=0)
    c = compile_table(t)
    box = (ANY, 0b011)
    assert c.essential(box) == {1}
    after = (ANY, 0b100)
    assert not c.is_safe(after) and c.essential(after) == {0}
    trace("value read outside its envelope", box_after_read_safe=False, read_next="a")


def torn_read():
    """AND, the source moves (a,b) atomically from (1,0) to (0,1) between the two reads."""
    t = table(2, [((ONE, ONE), 1)])
    history = [(1, 0), (0, 1)]
    a, b = history[0][0], history[1][1]
    assert t.eval([a, b]) == 1 and all(t.eval(h) == 0 for h in history)
    # rule 1: same version, else read again
    versions, reads = (0, 1), 2
    while len(set(versions)) > 1:
        versions, reads = (1, 1), reads + 2
    assert t.eval(history[1]) == 0
    # rule 2: at the end of the last read, a is already old; its envelope contains 0
    box = (ANY, ONE)
    assert not compile_table(t).is_safe(box) and compile_table(t).essential(box) == {0}
    trace("two reads from different versions", taken_as_fresh=1, any_true_instant=0, same_version=0, reads=reads,
          envelope_until_last_read="unsafe, read a again")


def sides_grow_while_reading():
    """AND, box {0,1} x {1} at the start, so only a is essential.  Until the read of a ends, the envelope of b grows to
    {0,1}; a = 1 is read, and b is 0 by then.  No value ever left its envelope, but one round is not enough for the
    outcome at the end of the read.  For the start instant the box is the old one, and one round is enough."""
    t = table(2, [((ONE, ONE), 1)])
    c = compile_table(t)
    start, end = (ANY, ONE), (ONE, ANY)
    assert c.essential(start) == {0} and c.is_safe((ONE, ONE))                 # fixed box, Proposition 2 (b)
    assert not c.is_safe(end) and c.essential(end) == {1}
    assert t.eval([1, 1]) == 1 and t.eval([1, 0]) == 0                         # start instant, end of the read
    trace("sides grow while reading", one_round_for_the_start="enough", one_round_for_the_end="not enough, read b")


def equal_local_counters():
    """Two independent sources whose counters show the same number, although the values never held together."""
    a = [(0, 1), (2, 0)]                                     # (from instant, value): counter 1 from 0, counter 2 from 2
    b = [(0, 0), (3, 1)]
    at = lambda h, s: [v for u, v in h if u <= s][-1]
    num = lambda h, s: sum(u <= s for u, _ in h)
    read_a, read_b = 1, 3                                    # a is read at 1 (counter 1), b at 3 (counter 2)
    assert (at(a, read_a), at(b, read_b)) == (1, 1) and all((at(a, s), at(b, s)) != (1, 1) for s in range(6))
    b2 = [(3, 1)]                                            # variant: source b starts counting at 3
    assert num(a, read_a) == num(b2, read_b) == 1
    # second look at every counter after the last read: a has moved on, so the read is repeated
    assert num(a, 4) != num(a, read_a)
    trace("equal numbers of independent counters", taken_as_one_instant=1, any_true_instant=0, second_look="a has changed, read again")


def reading_takes_time(runs=4000, seed=9):
    """Integer inputs that change by at most 1 per time unit, reads that take one or two units, envelope +- age.
    aged       after each round every side is aged to the end of the last read; answer for that instant, else go on
    snapshot   after 4 rounds: read everything, look at all counters again, accept if none has changed;
               the outcome holds at the end of the last read"""
    from test_core import random_table
    rng = random.Random(seed)
    first = more = budget = tries = given_up = naive_wrong = naive_open = naive = 0
    returned = returned_wrong = 0
    split = split_wrong = framed = 0
    while first + more + budget + given_up < runs:
        t = random_table(rng, rng.choice("UFP"))
        if not all(isinstance(d, Numeric) and d.cuts for d in t.domains):
            continue
        c, n = compile_table(t), t.n
        horizon = 400
        hist = []
        for d in t.domains:
            v, h = int(rng.choice(d.cuts)) + rng.randint(-1, 1), []
            for _ in range(horizon):
                h.append(v)
                v += rng.choice((-1, 0, 0, 0, 0, 0, 0, 1))
            hist.append(h)
        f = lambda s: t.eval([h[s] for h in hist])
        now = rng.randint(5, 10)
        when = [now - rng.randint(0, 5) for _ in range(n)]
        x = [hist[i][when[i]] for i in range(n)]
        box = lambda s: tuple(t.domains[i].interval(x[i] - (s - when[i]), x[i] + (s - when[i])) for i in range(n))
        rounds, old = 0, None
        while not c.is_safe(box(now)) and rounds < 4:
            need, begin = c.essential(box(now)), now
            stale = [1 << t.domains[i].atom(x[i]) if when[i] == begin else box(begin)[i] for i in range(n)]
            ends = []
            for i in need:
                when[i] = begin + rng.randint(1, 2)
                x[i] = hist[i][when[i]]
                stale[i] = 1 << t.domains[i].atom(x[i])
                ends.append(when[i])
            now = max(ends)
            rounds += 1
            if rounds == 1:                                  # the claim without time: one round, old sides kept
                naive += 1
                sure = c.is_safe(tuple(stale))
                naive_open += not sure
                naive_wrong += sure and rep(t, stale) != f(now)
        if c.is_safe(box(now)):
            assert rep(t, box(now)) == f(now)
            if rounds:
                first += rounds == 1
                more += rounds > 1
            continue
        for _ in range(30):
            tries += 1
            got = [now + rng.randint(1, 2) for _ in range(n)]
            last = max(got)
            look = [last + rng.randint(1, 2) for _ in range(n)]
            changes = lambda i, s: sum(a != b for a, b in zip(hist[i][:s], hist[i][1:s + 1]))
            now = max(look)
            if all(hist[i][got[i]] == hist[i][look[i]] for i in range(n)) and any(
                    changes(i, got[i]) != changes(i, look[i]) for i in range(n)):   # equal values, but changed in between
                returned += 1
                returned_wrong += t.eval([hist[i][got[i]] for i in range(n)]) != f(last)
            if all(changes(i, got[i]) == changes(i, look[i]) for i in range(n)):
                # the same try, but value and version come from two calls: the value one unit before the version
                split += 1
                split_wrong += t.eval([hist[i][got[i] - 1] for i in range(n)]) != f(last)
                if all(changes(i, got[i] - 1) == changes(i, got[i]) for i in range(n)):   # a counter read before the value agrees
                    framed += 1
                    assert t.eval([hist[i][got[i] - 1] for i in range(n)]) == f(last)
                assert t.eval([hist[i][got[i]] for i in range(n)]) == f(last)
                budget += 1
                break
        else:
            given_up += 1
    trace("reading takes time", decisions_with_a_read=runs, safe_after_one_round=first, after_two_to_four=more,
          by_snapshot=budget, snapshot_tries=tries, given_up=given_up, wrong=0,
          one_round_with_old_sides_wrong=naive_wrong, one_round_with_old_sides_open=naive_open, of=naive)
    trace("second look at values only", tries=tries, equal_values_but_changed_between=returned, wrong_among_them=returned_wrong)
    trace("value and version from two calls", accepted=split, wrong_among_them=split_wrong,
          value_between_two_equal_counters_accepted=framed, wrong_among_these=0)


def split_value_and_version():
    """AND.  At (1,0) the value a = 1 is read.  The source moves to (0,1).  Then the version of a is read, then b = 1 with its
    version.  The second look finds both versions unchanged, but (1,1) never held."""
    t = table(2, [((ONE, ONE), 1)])
    hist, version = [(1, 0), (0, 1), (0, 1), (0, 1)], [(0, 0), (1, 1), (1, 1), (1, 1)]
    a, b = hist[0][0], hist[2][1]
    va, vb = version[1][0], version[2][1]
    assert (va, vb) == version[3] and t.eval([a, b]) == 1 and all(t.eval(h) == 0 for h in hist)
    together = version[0][0] == version[3][0]                 # (value, version) in one operation: version 0 has changed
    framed = version[0][0] == version[1][0]                   # value between two reads of the counter: 0 and 1 differ
    assert not together and not framed
    trace("value and version read apart", second_look="passes, outcome 1", any_true_instant=0, read_in_one_operation="rejected",
          value_between_two_counter_reads="rejected")


def all_short_histories():
    """Every history of (a, b) over six steps, 4^6 = 4096.  The values of a and b are read at 0 and 2, their last versions at 4 and 5.
    First versions: with the value, or one step later.  Wrong: the pair that was read holds at none of the six steps."""
    n = {"together": [0, 0], "apart": [0, 0], "apart, value between two equal counters": [0, 0]}
    for h in product(product((0, 1), repeat=2), repeat=6):
        ver = [[sum(h[k][i] != h[k - 1][i] for k in range(1, s + 1)) for s in range(6)] for i in (0, 1)]
        wrong = (h[0][0], h[2][1]) not in h
        together = ver[0][0] == ver[0][4] and ver[1][2] == ver[1][5]
        apart = ver[0][1] == ver[0][4] and ver[1][3] == ver[1][5]
        framed = apart and ver[0][0] == ver[0][1] and ver[1][2] == ver[1][3]
        for k, accepted in zip(n, (together, apart, framed)):
            n[k][0] += accepted
            n[k][1] += accepted and wrong
    assert n["together"][1] == n["apart, value between two equal counters"][1] == 0 < n["apart"][1]
    trace("all histories of six steps", histories=4 ** 6, **{k.replace(", ", "_").replace(" ", "_") + "_accepted_and_wrong": v for k, v in n.items()})


def lifetime_starts_at_tau(runs=3000, seed=11):
    """The answer holds at tau, when the markers were sent, and arrives later.  A lifetime counts from tau."""
    tau, T, back = 100, 3, 105
    assert 106 < back + T and not 106 < tau + T and not 103 < tau + T and 102 < tau + T
    trace("lifetime of an answer for tau", tau=tau, T=T, last_marker_back=back, counted_from_the_return="pays at 106",
          counted_from_tau="refuses from 103 on, so at 105 and 106")
    from test_core import random_table
    rng = random.Random(seed)
    done = used = naive = naive_wrong = 0
    while done < runs:
        t = random_table(rng, rng.choice("UFP"))
        if not all(isinstance(d, Numeric) and d.cuts for d in t.domains):
            continue
        done += 1
        x = [int(rng.choice(d.cuts)) + rng.randint(-3, 3) for d in t.domains]
        drift = [rng.choice((-1, 0, 1)) for _ in x]            # each input moves in one direction, at most 1 per unit
        T = compile_table(t).lifetime(x, lambda i, m: min(t.domains[i].reach(x[i], a, 1, 1) for a in atoms_of(m)))
        delay = rng.randint(0, 5)
        for u in range(delay, delay + 6):                      # effect u units after tau, delay = arrival of the answer
            right = t.eval([v + u * d for v, d in zip(x, drift)]) == t.eval(x)
            if u < T:
                assert right
                used += 1
            if u - delay < T:
                naive += 1
                naive_wrong += not right
    trace("lifetime of late answers", runs=runs, counted_from_tau=used, wrong=0, counted_from_the_return=naive, wrong_then=naive_wrong)


def change_and_return():
    """AND, the source alternates (1,0), (0,1), (1,0), (0,1).  a = 1 is read, then b = 1, then both are looked at again.
    Both values are the same as before, but (1,1) never held.  Counters that only grow reveal it."""
    t = table(2, [((ONE, ONE), 1)])
    hist = [(1, 0), (0, 1), (1, 0), (0, 1)]
    a, b, a2, b2 = hist[0][0], hist[1][1], hist[2][0], hist[3][1]
    assert (a, b) == (a2, b2) == (1, 1) and t.eval([a, b]) == 1 and all(t.eval(h) == 0 for h in hist)
    counter = [0, 1, 2, 3]                                    # both inputs change in every step
    assert counter[0] != counter[2] and counter[1] != counter[3]
    trace("a value changes and returns", equal_values="accepted, outcome 1", any_true_instant=0, counters="differ, read again")


def lifetime_and_payment():
    """Approval at 0 with lifetime 10.  The payment runs at 10.5, the timer event is handled at 11."""
    T, pay, timer = 10, F(21, 2), 11
    model_at = lambda t: 1 if t < 5 else 2                 # variant: a new model version is released at 5
    timer_only = pay < timer                                # no timer seen yet, so the payment goes through
    check = lambda t, version: t < T and model_at(t) == version
    assert timer_only and not check(pay, 1)
    assert not check(6, 1) and check(4, 1)
    trace("payment after a late timer", timer_only="pays", check_at_the_effect="decide again",
          new_model_at_5="decide again", payment_at_4="pays")


def equality_at_T():
    """x = 0, E(t) = [-t, t]: x >= 1 and x > 1 have the same T = 1."""
    d = Numeric([1])
    out = {}
    for name, m in ((">=1", d.interval(1, inf)), (">1", d.interval(1, inf, lo_open=True))):
        c = compile_table(Table(["x"], [d], [Rule((m,), 1)], default=0))
        T = c.lifetime([0], lambda i, mask: min(d.reach(0, a, 1, 1) for a in atoms_of(mask)))
        out[name] = (T, c.is_safe((d.interval(-1, 1),)))
    assert out == {">=1": (1, False), ">1": (1, True)}
    trace("the instant t = T", certain_at_T_for_ge=False, certain_at_T_for_gt=True, rule="reuse only for t < T")


def mixed_ages():
    """Remaining lifetime with ages 3 and 0 and a bound of 1 per time unit: ages count."""
    d = Numeric([10])
    c = compile_table(Table("ab", [d, d], [Rule((d.interval(10, inf), d.interval(10, inf)), 1)], default=0))
    x, age = [4, 7], [3, 0]
    reach = lambda i, m: max(0, min(d.reach(x[i], a, 1, 1) for a in atoms_of(m)) - age[i])
    T = c.lifetime(x, reach)
    assert T == 3 and c.lifetime(x, lambda i, m: min(d.reach(x[i], a, 1, 1) for a in atoms_of(m))) == 6
    trace("inputs of different age", without_ages=6, with_ages=T)
    zero = c.lifetime([4, 7], lambda i, m: min(d.reach(x[i], a, 0, 0) for a in atoms_of(m)))
    assert zero == inf
    trace("no drift at all", lifetime="infinite")


def selector():
    """s = 1 ? a : b.  Three essential inputs, but two reads always suffice."""
    t = table(3, [((ONE, ONE, ANY), 1), ((ZERO, ANY, ONE), 1)])
    c = compile_table(t)
    assert c.essential((ANY,) * 3) == {0, 1, 2}
    worst = 0
    for x in product((0, 1), repeat=3):
        box, reads = (1 << x[0], ANY, ANY), 1
        while not c.is_safe(box):
            i = min(c.essential(box))
            box = box[:i] + (1 << x[i],) + box[i + 1:]
            reads += 1
        assert rep(t, box) == t.eval(x)
        worst = max(worst, reads)
    assert worst == 2
    trace("selector", essential=3, reads_one_by_one_at_most=worst)


# ---- push ---------------------------------------------------------------------------------------
def silent_change_in_a_zone():
    """AND, zones {0,1} x {0}.  a becomes 1 silently, then b reports 1."""
    t = table(2, [((ONE, ONE), 1)])
    c = compile_table(t)
    assert c.is_safe((ANY, ZERO))
    after = (ANY, ONE)                                       # a is only known to be in its zone
    assert t.eval([0, 1]) == 0 and not c.is_safe(after) and c.essential(after) == {0}
    trace("silent change inside a zone", old_value_of_a=0, truth=1, box_of_zones="unsafe, ask for a")


class Push:
    """Zones with numbers.  A source answers every new zone with an acknowledgement, or with its value if the
    value lies outside or was asked for.  Messages with an old number are ignored.  The cache serves an outcome
    only if every zone in use is acknowledged and the box of zones is safe."""

    def __init__(self, t, x, shuffle=None, newest=True):
        self.shuffle, self.newest = shuffle, newest         # shuffle: a random generator, zones may overtake each other
        self.t, self.c, self.n, self.x = t, compile_table(t), t.n, list(x)
        full = [d.full for d in t.domains]
        self.zone, self.num, self.acked = list(full), [0] * t.n, [False] * t.n      # cache
        self.at_source = [(0, m) for m in full]
        self.wire = [[] for _ in range(2 * t.n)]            # FIFO channels: to source i, from source i
        self.sent = 0
        for i in range(t.n):
            self.install(i, full[i], ask=True)

    def install(self, i, zone, ask):
        self.num[i] += 1
        self.zone[i], self.acked[i] = zone, False
        self.wire[i].append((self.num[i], zone, ask))
        self.sent += 1

    def change(self, i, v):
        self.x[i] = v
        num, zone = self.at_source[i]
        if not zone >> v & 1:
            self.wire[self.n + i].append((num, v))
            self.at_source[i] = (num, self.t.domains[i].full)       # one report per zone
            self.sent += 1

    def deliver(self, ch):
        msg = self.wire[ch].pop(self.shuffle.randrange(len(self.wire[ch])) if self.shuffle and ch < self.n else 0)
        if ch < self.n:
            num, zone, ask = msg
            if self.newest and num < self.at_source[ch][0]:
                return                                        # an older zone arrives late: ignored by the source
            inside = zone >> self.x[ch] & 1
            self.at_source[ch] = (num, zone if inside and not ask else self.t.domains[ch].full)
            self.wire[self.n + ch].append((num, None if inside and not ask else self.x[ch]))
            self.sent += 1
            return
        i, (num, v) = ch - self.n, msg
        if num != self.num[i]:
            return
        if v is None:
            self.acked[i] = True
            return
        # a value was reported: keep the other zones, choose a zone for this input that keeps the box safe
        box = tuple(1 << v if k == i else self.zone[k] for k in range(self.n))
        if self.c.is_safe(box):
            for a in atoms_of(self.t.domains[i].full):
                b = box[:i] + (box[i] | 1 << a,) + box[i + 1:]
                if self.c.is_safe(b):
                    box = b
            self.install(i, box[i], ask=False)
        else:
            self.install(i, 1 << v, ask=False)
            for k in self.c.essential(box) - {i}:
                self.install(k, self.t.domains[k].full, ask=True)

    def answer(self):
        if all(self.acked) and self.c.is_safe(tuple(self.zone)):
            return rep(self.t, self.zone)


def report_on_its_way():
    """f(x) = x, zone {0} confirmed.  In one world x stays 0, in the other it is 1 and the report is on its way.  The
    cache has the same local state in both, so no rule on this state can be right in both."""
    t = table(1, [((ONE,), 1)])
    worlds = []
    for moves in (False, True):
        p = Push(t, [0])
        while any(p.wire):
            p.deliver(next(k for k, w in enumerate(p.wire) if w))
        if moves:
            p.change(0, 1)
        worlds.append(((tuple(p.zone), tuple(p.num), tuple(p.acked), p.answer()), t.eval_atoms(p.x)))
    (a, truth_a), (b, truth_b) = worlds
    assert a == b and truth_a != truth_b
    trace("a report on its way", state_of_the_cache="the same", truth=f"{truth_a} or {truth_b}")


def old_zone_arrives_late():
    """f(x) = x.  Zone 1 = {0,1} is sent, then zone 2 = {0}.  Zone 2 arrives first and is confirmed, zone 1 comes later.
    If the source installs it, x can become 1 in silence, and the cache still answers 0 because of zone 2."""
    t = table(1, [((ONE,), 1)])
    out = {}
    for newest in (False, True):
        p = Push(t, [0], newest=newest)
        while any(p.wire):
            p.deliver(next(k for k, w in enumerate(p.wire) if w))
        n = p.num[0]
        p.num[0], p.zone[0], p.acked[0] = n + 2, ZERO, False
        for m in ((n + 2, ZERO, False), (n + 1, ANY, False)):   # order of arrival
            p.wire[0].append(m)
            p.deliver(0)
        while p.wire[1]:
            p.deliver(1)
        active = p.at_source[0][0]
        p.change(0, 1)
        while any(p.wire):
            p.deliver(next(k for k, w in enumerate(p.wire) if w))
        out[newest] = (p.answer(), active == n + 2)
    assert out == {False: (0, False), True: (1, True)}
    trace("an old zone arrives late", installed="answers 0, truth 1", ignored_by_the_source="right",
          active_number_with_the_marker="reveals the old zone")


def zones_overtake(runs=3000, seed=8):
    """Push with zones that may overtake each other on the way to a source.  After the last change all messages are
    delivered.  Then the cache must have the right outcome."""
    from test_core import random_table
    res = {}
    for newest in (False, True):
        rng, wrong, stuck = random.Random(seed), 0, 0
        for _ in range(runs):
            t = random_table(rng, rng.choice("UFP"))
            ax = [list(atoms_of(d.full)) for d in t.domains]
            p = Push(t, [rng.choice(a) for a in ax], shuffle=rng, newest=newest)
            for step in range(2000):
                open_ = [k for k, w in enumerate(p.wire) if w]
                if step < 30 and rng.random() < .3:
                    for i in rng.sample(range(t.n), rng.randint(1, t.n)):
                        p.change(i, rng.choice(ax[i]))
                elif open_:
                    p.deliver(rng.choice(open_))
                elif step >= 30:
                    break
            assert not any(p.wire)
            a = p.answer()
            stuck += a is None
            wrong += a is not None and a != t.eval_atoms(p.x)
        res[newest] = (wrong, stuck)
    assert res[True] == (0, 0)
    trace("zones overtake each other", runs=runs, every_zone_installed_wrong=res[False][0], every_zone_installed_no_answer=res[False][1],
          older_zones_ignored_wrong=0, older_zones_ignored_no_answer=0)


def push_with_bounded_delay(runs=1500, seed=10, d=3, change=.05, steps=60):
    """Whole protocol in time units.  Every message takes 0 to d units on an ordered channel, an input changes by at most 1
    per unit.  What the cache may conclude at instant s:
      confirmed zone, no report so far   the value was in the zone at some instant not more than d ago: either at s - d, or, if
                                         the zone is younger, when the confirmation was sent.  Side: zone widened by d
      value that arrived at r            it was read not before r - d.  Side: value widened by s - r + d
    A request is answered for the instant s if the box of these sides is safe.  Otherwise the essential inputs are read, at
    most four rounds, then snapshots with a second look at the counters, at most 30."""
    from test_core import random_table
    rng = random.Random(seed)
    N = dict(at_once=0, after_reads=0, by_snapshot=0, no_answer=0)
    waits, rounds_used, alone, alone_wrong, young, reads = [], [], 0, 0, 0, 0
    done = 0
    while done < runs:
        t = random_table(rng, rng.choice("UFP"))
        if not all(isinstance(q, Numeric) and q.cuts for q in t.domains):
            continue
        done += 1
        c, n = compile_table(t), t.n
        x = [int(rng.choice(q.cuts)) + rng.randint(-2, 2) for q in t.domains]
        ver, src = [0] * n, [(0, None)] * n
        down, up = [[] for _ in range(n)], [[] for _ in range(n)]        # (arrival, message)
        num, zone, conf, val = [0] * n, [None] * n, [None] * n, [(v, 0) for v in x]
        cell = lambda i, a, b: t.domains[i].interval(a, b)

        def send(ch, now, msg):
            ch.append((max(now + rng.randint(0, d), ch[-1][0] if ch else 0), msg))

        def side(i, now):
            v, r = val[i]
            a, b = v - (now - r + d), v + (now - r + d)
            if conf[i] is not None:
                a, b = max(a, zone[i][0] - d), min(b, zone[i][1] + d)
            assert a <= x[i] <= b
            return a, b

        def new_zone(i, now):
            """Widest zone around the last value, in steps of one unit, whose box stays safe with all sides widened."""
            z = [side(k, now) if zone[k] is None or conf[k] is None else (zone[k][0] - d, zone[k][1] + d) for k in range(n)]
            lo, hi = val[i][0], val[i][0]
            for a, b in ((-1, 0), (0, 1)) * 6:
                if c.is_safe(tuple(cell(k, *(z[k] if k != i else (lo + a - d, hi + b + d))) for k in range(n))):
                    lo, hi = lo + a, hi + b
            num[i] += 1
            zone[i], conf[i] = (lo, hi), None
            send(down[i], now, ("zone", num[i], lo, hi))

        for i in range(n):
            new_zone(i, 0)
        req, now = None, 0
        while now < steps or req:
            now += 1
            for i in range(n):
                if rng.random() < 2 * change:
                    x[i] += rng.choice((-1, 1))
                    ver[i] += 1
                k, z = src[i]
                if z and not z[0] <= x[i] <= z[1]:
                    send(up[i], now, ("report", k, x[i]))
                    src[i] = (k, None)
            for i in range(n):
                while down[i] and down[i][0][0] <= now:
                    m = down[i].pop(0)[1]
                    if m[0] == "read":
                        send(up[i], now, ("value", m[1], x[i], ver[i]))
                    elif m[2] <= x[i] <= m[3]:
                        src[i] = (m[1], m[2:])
                        send(up[i], now, ("confirm", m[1], now))
                    else:
                        src[i] = (m[1], None)
                        send(up[i], now, ("report", m[1], x[i]))
            fresh = []
            for i in range(n):
                while up[i] and up[i][0][0] <= now:
                    m = up[i].pop(0)[1]
                    if m[0] == "confirm":
                        if m[1] == num[i]:
                            conf[i] = m[2]
                    else:
                        val[i] = (m[2], now)
                        if m[0] == "report" and m[1] == num[i]:
                            conf[i], zone[i] = None, None
                            fresh.append(i)
                        if m[0] == "value" and req and m[1] == req["id"]:
                            req["got"][i] = (m[2], m[3])
            for i in fresh:
                new_zone(i, now)
            if req is None and now <= steps and now > 2 * d and rng.random() < .5:
                req = dict(start=now, rounds=0, ask=set(), got={}, id=now, look=None, tries=0)
                if all(q is not None for q in conf) and c.is_safe(tuple(cell(i, *zone[i]) for i in range(n))):
                    alone += 1
                    alone_wrong += rep(t, tuple(cell(i, *zone[i]) for i in range(n))) != t.eval(x)
            if req is None or req["ask"] - set(req["got"]):
                continue
            box = tuple(cell(i, *side(i, now)) for i in range(n))
            how = None
            if c.is_safe(box):
                assert rep(t, box) == t.eval(x)
                how = "after_reads" if req["rounds"] else "at_once"
                young += any(q is not None and now - q < d for q in conf)
            elif req["rounds"] < 4:
                req["ask"] = c.essential(box)
            else:
                req["ask"] = set(range(n))
                if req["look"] and req["look"][0] == req["got"]:
                    assert t.eval([req["got"][i][0] for i in range(n)]) == req["look"][1]
                    how = "by_snapshot"
                elif req["rounds"] >= 5:
                    req["tries"] += 1
                    # all counters are looked at again: they enclose the present instant if none has changed
                    req["look"] = (req["got"], t.eval(x))
                if req["tries"] > 30:
                    how = "no_answer"
            if how:
                N[how] += 1
                if how != "at_once":
                    waits.append(now - req["start"])
                    rounds_used.append(req["rounds"])
                    for i in sorted(req["ask"]):              # new zones around the values read
                        new_zone(i, now)
                req = None
                continue
            req["rounds"] += 1
            req["got"], req["id"] = {}, (now, req["rounds"])
            reads += len(req["ask"])
            for i in req["ask"]:
                send(down[i], now, ("read", req["id"]))
    waits.sort()
    trace("push with a bounded delay", runs=runs, delay=d, requests=sum(N.values()), **N, wrong=0, values_read=reads,
          wait_95_of_all=sorted([0] * N["at_once"] + waits)[int(.95 * sum(N.values()))],
          wait_median=waits[len(waits) // 2], wait_95=waits[int(.95 * len(waits))], wait_max=waits[-1],
          answers_with_a_zone_younger_than_the_delay=young, zones_alone=alone, zones_alone_wrong=alone_wrong)


def push_with_barrier(runs=3000, seed=8, overtake=False):
    """The answer that stays right with any delay: when all zones are confirmed, the cache notes its answer and sends a
    marker to every source.  A source returns the marker on the same ordered channel as its reports.  If all markers
    come back before any report or new zone, no source had left its zone when the markers were sent.  The answer is then
    the outcome at that instant.  Otherwise the cache handles the reports and tries again."""
    from test_core import random_table
    rng = random.Random(seed)
    answered = repeated = also_now = 0
    for _ in range(runs):
        t = random_table(rng, rng.choice("UFP"))
        ax = [list(atoms_of(d.full)) for d in t.domains]
        p = Push(t, [rng.choice(a) for a in ax])
        open_req = None
        for step in range(150):
            busy = [k for k, w in enumerate(p.wire) if w]
            if step < 110 and rng.random() < .1:
                for i in rng.sample(range(t.n), rng.randint(1, t.n)):
                    p.change(i, rng.choice(ax[i]))
            elif open_req is None and p.answer() is not None:
                open_req = dict(num=tuple(p.num), said=p.answer(), truth=t.eval_atoms(p.x), back=set())
                for i in range(t.n):
                    p.wire[i].append("marker")
            elif busy:
                ch = rng.choice(busy)
                if overtake and ch < t.n:                    # any message to a source may arrive next
                    p.wire[ch].insert(0, p.wire[ch].pop(rng.randrange(len(p.wire[ch]))))
                if p.wire[ch][0] == "marker" or isinstance(p.wire[ch][0], int):
                    m = p.wire[ch].pop(0)
                    if ch < t.n:                             # the source returns the number of its active zone
                        p.wire[t.n + ch].append(p.at_source[ch][0])
                    else:
                        open_req["back"].add(ch - t.n)
                        open_req["active"] = open_req.get("active", ()) + ((ch - t.n, m),)
                else:
                    p.deliver(ch)
            if open_req and len(open_req["back"]) == t.n:
                if tuple(p.num) == open_req["num"] and all(p.acked) and all(open_req["num"][i] == m for i, m in open_req["active"]):
                    assert open_req["said"] == open_req["truth"]
                    answered += 1
                    also_now += open_req["said"] == t.eval_atoms(p.x)
                else:
                    repeated += 1
                open_req = None
    trace("push with a marker" + (", zones may overtake" if overtake else ""), runs=runs, answers=answered, wrong_at_the_instant_of_the_markers=0, tried_again=repeated,
          still_the_outcome_when_the_last_marker_is_back=also_now)


def push_with_barrier_unordered():
    push_with_barrier(overtake=True)


def push_with_races(runs=3000, seed=8):
    """Random changes interleaved with random delivery.  Whenever nothing is in transit, a served outcome is right,
    and the protocol always reaches such a state once the inputs stop changing."""
    from test_core import random_table
    rng = random.Random(seed)
    quiet = right = busy_wrong = busy = 0
    for _ in range(runs):
        t = random_table(rng, rng.choice("UFP"))
        ax = [list(atoms_of(d.full)) for d in t.domains]
        p = Push(t, [rng.choice(a) for a in ax])
        for step in range(60):
            open_ = [k for k, w in enumerate(p.wire) if w]
            if step < 30 and rng.random() < .3:
                for i in rng.sample(range(t.n), rng.randint(1, t.n)):       # several inputs may change at once
                    p.change(i, rng.choice(ax[i]))
            elif open_:
                p.deliver(rng.choice(open_))
            a = p.answer()
            if any(p.wire):
                busy += a is not None
                busy_wrong += a is not None and a != t.eval_atoms(p.x)
            elif a is not None:
                quiet += 1
                assert a == t.eval_atoms(p.x)
        for _ in range(2000):
            open_ = [k for k, w in enumerate(p.wire) if w]
            if not open_:
                break
            p.deliver(rng.choice(open_))
        assert not any(p.wire) and p.answer() == t.eval_atoms(p.x)
        right += 1
    trace("push with races", runs=runs, settled_and_right=right, answers_with_empty_channels=quiet, wrong=0,
          answers_with_messages_in_transit=busy, wrong_among_them=busy_wrong)


# ---- graphs and representation --------------------------------------------------------------------
def shared_input():
    """n copies of x XOR x, combined by OR: constant 0, but pair propagation asks for all n inputs."""
    xor = lambda: table(2, [((ONE, ZERO), 1), ((ZERO, ONE), 1)])
    copy = lambda: table(1, [((ONE,), 1)])
    for n in range(1, 7):
        nodes, tops = [], []
        for i in range(n):
            nodes += [(copy(), [("free", i)]), (copy(), [("free", i)])]
            nodes.append((xor(), [("node", len(nodes) - 2), ("node", len(nodes) - 1)]))
            tops.append(("node", len(nodes) - 1))
        for a in tops[1:]:                                    # OR in a chain, tables stay small
            nodes.append((table(2, [((ONE, ANY), 1), ((ZERO, ONE), 1)]), [tops[0], a]))
            tops[0] = ("node", len(nodes) - 1)
        g = DRG([B01] * n, nodes)
        box = (ANY,) * n
        assert {g.run(c)[-1] for c in product((0, 1), repeat=n)} == {0}
        assert g.essential(box) == g.essential(box, direct=True) == set(range(n))
    trace("x XOR x, n copies, n = 1..6", essential=0, asked_by_pair_propagation="n")


def pairs_table(n, order):
    """Outcome 1 iff x_i = y_i = 1 for some i.  order: position of (i, 0) for x_i and (i, 1) for y_i."""
    pos = {v: k for k, v in enumerate(order)}
    rows = [(tuple(ONE if k in (pos[i, 0], pos[i, 1]) else ANY for k in range(2 * n)), 1) for i in range(n)]
    return table(2 * n, rows, default=None, hit="A")


def list_against_diagram():
    rows = []
    for n in range(1, 11):
        near = Diagram(pairs_table(n, [(i, b) for i in range(n) for b in (0, 1)]))
        far = Diagram(pairs_table(n, [(i, b) for b in (0, 1) for i in range(n)]))
        nulls = sum(r.output is None for r in near.boxes())
        assert nulls >= 2 ** n and near.nodes == 2 * n + 2
        rows.append(dict(pairs=n, null_boxes=nulls, boxes=near.paths(), nodes=near.nodes, nodes_bad_order=far.nodes))
    print("  pairs table:", rows[4], rows[-1])
    LOG.append(dict(trace="list of boxes against shared diagram", rows=rows))


def burden():
    """disposable * factor > instalment  against  burden < factor, burden = instalment / disposable (infinite if
    disposable <= 0).  Precondition: instalment > 0, factor > 0."""
    n = 0
    for d in [F(k, 3) for k in range(-9, 40)] + [F(0)]:
        for inst in [F(k, 7) for k in range(1, 40)]:
            for f in (F(6, 10), F(7, 10), F(8, 10)):
                b = inst / d if d > 0 else inf
                assert (d * f > inst) == (b < f)
                n += 1
        for f in (F(6, 10), F(7, 10), F(8, 10)):              # exact equality
            if d > 0:
                assert not d * f > d * f and not (d * f / d < f)
                n += 1
    wrong = F(1) / F(-1) < F(6, 10)                            # division without the precondition
    assert wrong and not F(-1) * F(6, 10) > 1
    trace("affordability as a ratio", cases=n, differences=0, dividing_by_a_negative_income="wrong")


if __name__ == "__main__":
    for f in (cached_value_outside, partial_refresh, read_outside_envelope, torn_read, sides_grow_while_reading,
              equal_local_counters, change_and_return, split_value_and_version, all_short_histories, reading_takes_time, lifetime_and_payment, lifetime_starts_at_tau, equality_at_T,
              mixed_ages, selector, silent_change_in_a_zone, report_on_its_way, push_with_races, push_with_bounded_delay,
              push_with_barrier, push_with_barrier_unordered, old_zone_arrives_late, zones_overtake, shared_input, list_against_diagram, burden):
        f()
    json.dump(LOG, open("results/test_protocol.json", "w"), indent=1, default=str)
