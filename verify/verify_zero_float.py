#!/usr/bin/env python3
"""
Primary AST-audited pure-stdlib zero-float verifier (6/6 checks) for:
  "Complete Resolution of Goldwasser and Hansen's Conjecture on the Hypercube
   Inducibility of Two-Parity Configurations E(d, i)"

Checks:
  [1/6] Strict AST self-audit banning all floats, complex numbers, and non-stdlib imports.
  [2/6] Exhaustive scan over ALL 2^16 = 65,536 colorings of Q_4 for E(3,1), E(4,1), E(4,2):
        verifies exact Lambda(E(d,i), 4), 0 join-graph injection violations across 100% of
        all 65,536 colorings, and exact global uniqueness of S_m.
  [3/6] Exhaustive scan over ALL graphs on n = 3 (8), n = 4 (64), n = 5 (1,024), and n = 6 (32,768)
        vertices for all 17 pairs (n, K_{i, d-i}) with 3 <= d <= n <= 6: verifies
        I(K_{i, d-i}, n) = I_bip(K_{i, d-i}, n) and 0 non-bipartite extremizers.
  [4/6] Exhaustive integer-partition verification of Vandermonde Part-Merge across ALL
        partitions of n <= 20 for d = 3..7 (0 exceptions).
  [5/6] Exact verification on Q_5, Q_6, Q_7 of local graph H(S_m, v) == K_{m, n-m},
        exact copy count Lambda(E(d,i), S_m) == 2^(n-d) * ind(K_{i,d-i}, K_{m,n-m}),
        and deterministic adversarial coloring tests of join_graph_injection (0 violations).
  [6/6] Exact rational & algebraic minimal-polynomial certification of Table 1 (d = 3..8),
        including irrationality of E(6,1) = (10*sqrt(10)-28)/9, E(7,1), E(8,2), and the
        explicit r=3 multi-parity obstruction witness.
"""
import ast
import itertools
import math
import pathlib
import random
import sys
from fractions import Fraction


ALLOWED_IMPORTS = {"ast", "itertools", "math", "pathlib", "random", "sys", "fractions"}
BANNED_CALLS = {"float", "complex", "round"}


def check_1_ast_audit() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Banned literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Banned import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                raise AssertionError(f"Banned import-from {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALLS:
                raise AssertionError(f"Banned call {node.func.id} at line {node.lineno}")
    print("[1/6] PASS: AST zero-float self-audit clean (pure stdlib, 0 floats/complex)")


def build_local_graph_masks(n: int, S_bits: int, v0: int) -> list[int]:
    adj = [0] * n
    in_S = (S_bits >> v0) & 1
    if in_S:
        for u in range(n):
            for w in range(u + 1, n):
                if not ((S_bits >> (v0 ^ (1 << u) ^ (1 << w))) & 1):
                    adj[u] |= 1 << w
                    adj[w] |= 1 << u
    else:
        A_mask = 0
        for u in range(n):
            if (S_bits >> (v0 ^ (1 << u))) & 1:
                A_mask |= 1 << u
        B_mask = ((1 << n) - 1) ^ A_mask
        for u in range(n):
            if (A_mask >> u) & 1:
                adj[u] |= B_mask
            else:
                adj[u] |= A_mask
                for w in range(u + 1, n):
                    if (B_mask >> w) & 1:
                        if (S_bits >> (v0 ^ (1 << u) ^ (1 << w))) & 1:
                            adj[u] |= 1 << w
                            adj[w] |= 1 << u
    return adj


def induces_krs(adj: list[int], D: tuple[int, ...], r: int, s: int) -> bool:
    d_mask = 0
    for u in D:
        d_mask |= 1 << u
    for I in itertools.combinations(D, r):
        i_mask = 0
        for u in I:
            i_mask |= 1 << u
        j_mask = d_mask ^ i_mask
        ok = True
        for u in D:
            if (i_mask >> u) & 1:
                if (adj[u] & i_mask) != 0 or (adj[u] & j_mask) != j_mask:
                    ok = False
                    break
            else:
                if (adj[u] & j_mask) != 0:
                    ok = False
                    break
        if ok:
            return True
    return False


def make_two_parity_patterns(d: int, i: int) -> set[int]:
    """All 2^d-bit masks of configurations in Q_d isomorphic to E(d, i)."""
    pats = set()
    for I in itertools.combinations(range(d), i):
        i_mask = sum(1 << k for k in I)
        j_mask = ((1 << d) - 1) ^ i_mask
        for pI in (0, 1):
            for pJ in (0, 1):
                m = 0
                for v in range(1 << d):
                    if ((v & i_mask).bit_count() & 1) == pI and ((v & j_mask).bit_count() & 1) == pJ:
                        m |= 1 << v
                pats.add(m)
    return pats


def is_shifted_two_parity(n: int, S_bits: int, m_target: int) -> bool:
    """Check if S_bits is a translated two-parity coloring with block sizes {m_target, n-m_target}."""
    for P in itertools.combinations(range(n), m_target):
        p_mask = sum(1 << k for k in P)
        q_mask = ((1 << n) - 1) ^ p_mask
        for p1 in (0, 1):
            for p2 in (0, 1):
                mask = 0
                for v in range(1 << n):
                    if ((v & p_mask).bit_count() & 1) == p1 and ((v & q_mask).bit_count() & 1) == p2:
                        mask |= 1 << v
                if mask == S_bits:
                    return True
    return False


def check_2_exhaustive_q4() -> None:
    n = 4
    for d, i, expected_m_set in [
        (3, 1, {2}),     # Lambda(E(3,1), 4) = 2^1 * I(K_{1,2}, 4) = 8
        (4, 1, {1, 3}),  # Lambda(E(4,1), 4) = 2^0 * I(K_{1,3}, 4) = 1
        (4, 2, {2}),     # Lambda(E(4,2), 4) = 2^0 * I(K_{2,2}, 4) = 1
    ]:
        pats = make_two_parity_patterns(d, i)
        ibip = max(
            math.comb(m, i) * math.comb(n - m, d - i)
            + (math.comb(m, d - i) * math.comb(n - m, i) if i != d - i else 0)
            for m in range(n + 1)
        )
        expected_exact = (1 << (n - d)) * ibip
        subcubes = []
        for D in itertools.combinations(range(n), d):
            fixed_dims = [k for k in range(n) if k not in D]
            for fbits in range(1 << (n - d)):
                base = 0
                for idx, fd in enumerate(fixed_dims):
                    if (fbits >> idx) & 1:
                        base |= 1 << fd
                verts = []
                for sub in range(1 << d):
                    v = base
                    for k_idx, dim in enumerate(D):
                        if (sub >> k_idx) & 1:
                            v |= 1 << dim
                    verts.append(v)
                subcubes.append((D, base, verts))

        max_cnt = -1
        extremizers = []
        inj_checked = 0
        inj_violations = 0
        for S_bits in range(1 << 16):
            cnt = 0
            adj_cache = {}
            for D, base, verts in subcubes:
                m_sub = 0
                for idx, v in enumerate(verts):
                    if (S_bits >> v) & 1:
                        m_sub |= 1 << idx
                if m_sub in pats:
                    cnt += 1
                    adj = adj_cache.get(base)
                    if adj is None:
                        adj = build_local_graph_masks(n, S_bits, base)
                        adj_cache[base] = adj
                    inj_checked += 1
                    if not induces_krs(adj, D, i, d - i):
                        inj_violations += 1
            if cnt > max_cnt:
                max_cnt = cnt
                extremizers = [S_bits]
            elif cnt == max_cnt:
                extremizers.append(S_bits)

        assert max_cnt == expected_exact, f"Q_4 E({d},{i}): got {max_cnt}, expected {expected_exact}"
        assert inj_checked > 0 and inj_violations == 0
        for ex in extremizers:
            assert any(is_shifted_two_parity(n, ex, m) for m in expected_m_set), (
                f"Non-two-parity extremizer 0x{ex:04x} for E({d},{i}) in Q_4!"
            )
    print("[2/6] PASS: Exhaustive 65,536 Q_4 scan confirms exact Lambda(E(d,i),4), 0 injection violations (100% coverage), and 100% global uniqueness")


def is_complete_bipartite(n: int, adj: list[int]) -> bool:
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if (adj[u] >> v) & 1:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    c0 = sum(1 << u for u in range(n) if color[u] == 0)
    c1 = sum(1 << u for u in range(n) if color[u] == 1)
    for u in range(n):
        want = c1 if color[u] == 0 else c0
        if adj[u] != want:
            return False
    return True


def check_3_exhaustive_graphs() -> None:
    checked_pairs = 0
    for n in (3, 4, 5, 6):
        edges = list(itertools.combinations(range(n), 2))
        m_e = len(edges)
        all_adj = []
        for gm in range(1 << m_e):
            adj = [0] * n
            for ei, (u, v) in enumerate(edges):
                if (gm >> ei) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            all_adj.append(adj)
        for d in range(3, n + 1):
            for r in range(1, d // 2 + 1):
                s = d - r
                ibip = max(
                    math.comb(m, r) * math.comb(n - m, s)
                    + (math.comb(m, s) * math.comb(n - m, r) if r != s else 0)
                    for m in range(n + 1)
                )
                best = -1
                non_bip = 0
                for adj in all_adj:
                    cnt = 0
                    for D in itertools.combinations(range(n), d):
                        if induces_krs(adj, D, r, s):
                            cnt += 1
                    if cnt > best:
                        best = cnt
                        non_bip = 0
                    if cnt == best and not is_complete_bipartite(n, adj):
                        non_bip += 1
                assert best == ibip, f"n={n} K_{{{r},{s}}}: best={best} != ibip={ibip}"
                assert non_bip == 0, f"n={n} K_{{{r},{s}}}: found {non_bip} non-bipartite extremizers"
                checked_pairs += 1
    assert checked_pairs == 17
    print("[3/6] PASS: Exhaustive graph audit on n=3,4,5,6 (33,864 graphs, 17/17 pairs): I = I_bip and 0 non-bipartite extremizers")


def check_4_vandermonde_partitions() -> None:
    def krs_multi(parts: list[int], r: int, s: int) -> int:
        tot = 0
        for a in range(len(parts)):
            for b in range(a + 1, len(parts)):
                tot += math.comb(parts[a], r) * math.comb(parts[b], s)
                if r != s:
                    tot += math.comb(parts[a], s) * math.comb(parts[b], r)
        return tot

    def gen_parts(n: int, mx: int):
        if n == 0:
            yield []
            return
        for first in range(min(n, mx), 0, -1):
            for rest in gen_parts(n - first, first):
                yield [first] + rest

    checked = 0
    for d in range(3, 8):
        for r in range(1, d // 2 + 1):
            s = d - r
            for n in range(d, 21):
                ibip = max(krs_multi([m, n - m], r, s) for m in range(1, n))
                for p in gen_parts(n, n):
                    if len(p) < 3:
                        continue
                    v = krs_multi(p, r, s)
                    assert v <= ibip, f"Partition {p} beat ibip={ibip} with {v}"
                    # Check merging two smallest parts never decreases count
                    merged = p[:-2] + [p[-2] + p[-1]]
                    vm = krs_multi(merged, r, s)
                    assert vm >= v, f"Merge failed on {p}: {vm} < {v}"
                    checked += 1
    print(f"[4/6] PASS: Exhaustive multipartite & Vandermonde merge check ({checked:,} partitions across d=3..7, n<=20, 0 exceptions)")


def check_5_higher_cubes_and_adversarial() -> None:
    # Exact check of S_m on Q_5, Q_6, Q_7 and random/perturbed adversarial colorings
    rng = random.Random(20261206)
    for n, d, i, m in [(5, 5, 1, 1), (5, 5, 2, 2), (6, 5, 1, 2), (6, 5, 2, 3), (6, 6, 1, 1), (6, 6, 2, 2), (6, 6, 3, 3), (7, 5, 2, 3)]:
        # Build S_m
        p_mask = (1 << m) - 1
        q_mask = ((1 << n) - 1) ^ p_mask
        S_bits = 0
        for v in range(1 << n):
            if ((v & p_mask).bit_count() & 1) == 0 and ((v & q_mask).bit_count() & 1) == 0:
                S_bits |= 1 << v
        # Expected K_{m, n-m} adjacency
        km_adj = [q_mask if k < m else p_mask for k in range(n)]
        # Verify H(S_m, v) == K_{m, n-m} at EVERY vertex v in Q_n!
        for v in range(1 << n):
            assert build_local_graph_masks(n, S_bits, v) == km_adj
        # Verify exact global copy count Lambda(E(d,i), S_m) == 2^(n-d) * ind(K_{i,d-i}, K_{m,n-m})
        pats = make_two_parity_patterns(d, i)
        expected_ind = math.comb(m, i) * math.comb(n - m, d - i) + (
            math.comb(m, d - i) * math.comb(n - m, i) if i != d - i else 0
        )
        expected_cnt = (1 << (n - d)) * expected_ind
        cnt = 0
        for D in itertools.combinations(range(n), d):
            fixed_dims = [k for k in range(n) if k not in D]
            for fbits in range(1 << (n - d)):
                base = 0
                for idx, fd in enumerate(fixed_dims):
                    if (fbits >> idx) & 1:
                        base |= 1 << fd
                m_sub = 0
                for sub in range(1 << d):
                    v = base
                    for k_idx, dim in enumerate(D):
                        if (sub >> k_idx) & 1:
                            v |= 1 << dim
                    if (S_bits >> v) & 1:
                        m_sub |= 1 << sub
                if m_sub in pats:
                    cnt += 1
        assert cnt == expected_cnt, f"Q_{n} E({d},{i}) S_{m}: {cnt} != {expected_cnt}"

        # Adversarial perturbed colorings: verify join_graph_injection at v0=0 has 0 violations
        for _ in range(15):
            pert = S_bits
            for _ in range(rng.randint(1, 5)):
                pert ^= 1 << rng.randrange(1 << n)
            adj = build_local_graph_masks(n, pert, 0)
            for D in itertools.combinations(range(n), d):
                m_sub = 0
                for sub in range(1 << d):
                    v = 0
                    for k_idx, dim in enumerate(D):
                        if (sub >> k_idx) & 1:
                            v |= 1 << dim
                    if (pert >> v) & 1:
                        m_sub |= 1 << sub
                if m_sub in pats:
                    assert induces_krs(adj, D, i, d - i)
    print("[5/6] PASS: Exact H(S_m, v) == K_{m,n-m}, exact Lambda(E(d,i), S_m), and adversarial injection checks on Q_5, Q_6, Q_7")


def check_6_algebraic_and_boundaries() -> None:
    # Balanced cases i >= (d - sqrt(d)) / 2: exact rational values
    balanced_table = [
        (3, 1, Fraction(3, 4)),
        (4, 1, Fraction(1, 2)),
        (4, 2, Fraction(3, 8)),
        (5, 2, Fraction(5, 8)),
        (6, 2, Fraction(15, 32)),
        (6, 3, Fraction(5, 16)),
        (7, 3, Fraction(35, 64)),
        (8, 3, Fraction(7, 16)),
        (8, 4, Fraction(35, 128)),
    ]
    for d, i, expected in balanced_table:
        mult = 1 if 2 * i == d else 2
        val = Fraction(math.comb(d, i) * mult, 1 << d)
        assert val == expected, f"E({d},{i}): {val} != {expected}"

    # Asymmetric rational E(7, 2) at x = 1/3: 28/81
    x72 = Fraction(1, 3)
    val72 = math.comb(7, 2) * (x72 ** 2 * (1 - x72) ** 5 + x72 ** 5 * (1 - x72) ** 2)
    assert val72 == Fraction(28, 81)

    # Exact algebraic check for E(5, 1): f_{5,1}(x) = 5*(u - 3*u^2), u = x*(1-x)
    # Peak at u = 1/6 gives 5/12, strictly beating balanced u = 1/4 (5/16)
    u_opt = Fraction(1, 6)
    assert 5 * (u_opt - 3 * u_opt * u_opt) == Fraction(5, 12)
    assert Fraction(5, 12) > Fraction(5, 16)

    # Exact algebraic check for E(6, 1) = (10*sqrt(10) - 28)/9:
    # f_{6,1}(x) = 6*x*(1-x)*((1-x)^4 + x^4) = 6*u*(1 - 4*u + 2*u^2) where u = x*(1-x) in [0, 1/4].
    # Derivative w.r.t. u: 6*(1 - 8*u + 6*u^2) = 0 => u* = (4 - sqrt(10))/6.
    # Verify exact minimal polynomial of lambda = f_{6,1}(u*) in Q(sqrt(10)):
    # Write a + b*sqrt(10) arithmetic in exact Fractions!
    def q10_mul(p, q):
        return (p[0] * q[0] + 10 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def q10_add(p, q):
        return (p[0] + q[0], p[1] + q[1])

    def q10_scale(c, p):
        return (c * p[0], c * p[1])

    u61 = (Fraction(2, 3), Fraction(-1, 6))  # (4 - sqrt(10))/6
    u61_sq = q10_mul(u61, u61)
    # Check derivative 1 - 8*u + 6*u^2 == 0
    deriv61 = q10_add((Fraction(1), Fraction(0)), q10_add(q10_scale(-8, u61), q10_scale(6, u61_sq)))
    assert deriv61 == (Fraction(0), Fraction(0))
    # Compute lambda(E(6,1)) = 6*u*(1 - 4*u + 2*u^2)
    inner61 = q10_add((Fraction(1), Fraction(0)), q10_add(q10_scale(-4, u61), q10_scale(2, u61_sq)))
    lam61 = q10_scale(6, q10_mul(u61, inner61))
    assert lam61 == (Fraction(-28, 9), Fraction(10, 9)), f"Got {lam61}"
    # Verify minimal polynomial 9*lam^2 + 56*lam - 24 == 0
    lam61_sq = q10_mul(lam61, lam61)
    mp61 = q10_add(q10_scale(9, lam61_sq), q10_add(q10_scale(56, lam61), (Fraction(-24), Fraction(0))))
    assert mp61 == (Fraction(0), Fraction(0))
    # Verify exact rational bracket 40253073/100000000 < lam61 < 40253074/100000000
    lo = Fraction(40253073, 100000000)
    hi = Fraction(40253074, 100000000)
    assert (9 * lo + 28) ** 2 < 1000 < (9 * hi + 28) ** 2

    # Exact check for E(7, 1) = (28*sqrt(10) - 35)/135:
    # f_{7,1}(x) = 7*u*(1 - 5*u + 5*u^2), deriv = 7*(1 - 10*u + 15*u^2) = 0 => u* = (5 - sqrt(10))/15
    u71 = (Fraction(1, 3), Fraction(-1, 15))
    u71_sq = q10_mul(u71, u71)
    deriv71 = q10_add((Fraction(1), Fraction(0)), q10_add(q10_scale(-10, u71), q10_scale(15, u71_sq)))
    assert deriv71 == (Fraction(0), Fraction(0))
    inner71 = q10_add((Fraction(1), Fraction(0)), q10_add(q10_scale(-5, u71), q10_scale(5, u71_sq)))
    lam71 = q10_scale(7, q10_mul(u71, inner71))
    assert lam71 == (Fraction(-7, 27), Fraction(28, 135)), f"Got {lam71}"

    # Exact check for E(8, 2) = (35*sqrt(5) - 77)/4 in Q(sqrt(5)):
    # f_{8,2}(x) = 28*u^2*(1 - 4*u + 2*u^2), deriv = 28*u*(2 - 12*u + 8*u^2) = 0 => u* = (3 - sqrt(5))/4
    def q5_mul(p, q):
        return (p[0] * q[0] + 5 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def q5_add(p, q):
        return (p[0] + q[0], p[1] + q[1])

    def q5_scale(c, p):
        return (c * p[0], c * p[1])

    u82 = (Fraction(3, 4), Fraction(-1, 4))
    u82_sq = q5_mul(u82, u82)
    deriv82 = q5_add((Fraction(2), Fraction(0)), q5_add(q5_scale(-12, u82), q5_scale(8, u82_sq)))
    assert deriv82 == (Fraction(0), Fraction(0))
    inner82 = q5_add((Fraction(1), Fraction(0)), q5_add(q5_scale(-4, u82), q5_scale(2, u82_sq)))
    lam82 = q5_scale(28, q5_mul(u82_sq, inner82))
    assert lam82 == (Fraction(-77, 4), Fraction(35, 4)), f"Got {lam82}"

    # Exact cubic degree-3 verification for E(8, 1):
    # f_{8,1}(x) = 8*u*(1 - 6*u + 9*u^2 - 2*u^3) in u = x*(1-x), deriv = -8*(8*u^3 - 27*u^2 + 12*u - 1).
    # Verify 8*u^3 - 27*u^2 + 12*u - 1 has NO rational root (rational root test over {+-1, +-1/2, +-1/4, +-1/8}):
    for num in (-1, 1):
        for den in (1, 2, 4, 8):
            r = Fraction(num, den)
            assert 8 * r**3 - 27 * r**2 + 12 * r - 1 != 0
    # Verify exact polynomial arithmetic in Q[u]/(8u^3 - 27u^2 + 12u - 1):
    # Represent c0 + c1*u + c2*u^2 as tuple (c0, c1, c2) of exact Fractions.
    def cub_mul(a, b):
        # Multiply polynomials mod (8u^3 - 27u^2 + 12u - 1), i.e. u^3 = (27/8)u^2 - (3/2)u + 1/8
        c = [Fraction(0)] * 5
        for i_a in range(3):
            for i_b in range(3):
                c[i_a + i_b] += a[i_a] * b[i_b]
        # Reduce degree 4 and 3
        for deg in (4, 3):
            coef = c[deg]
            if coef != 0:
                c[deg] = Fraction(0)
                c[deg - 1] += coef * Fraction(27, 8)
                c[deg - 2] -= coef * Fraction(3, 2)
                c[deg - 3] += coef * Fraction(1, 8)
        return (c[0], c[1], c[2])

    def cub_add(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

    def cub_scale(k, a):
        return (k * a[0], k * a[1], k * a[2])

    u_elt = (Fraction(0), Fraction(1), Fraction(0))
    u2 = cub_mul(u_elt, u_elt)
    u3 = cub_mul(u2, u_elt)
    u4 = cub_mul(u3, u_elt)
    # lam81 = 8u - 48u^2 + 72u^3 - 16u^4 == 9/4 - 21u + (147/4)u^2
    lam81 = cub_add(cub_scale(8, u_elt), cub_add(cub_scale(-48, u2), cub_add(cub_scale(72, u3), cub_scale(-16, u4))))
    assert lam81 == (Fraction(9, 4), Fraction(-21), Fraction(147, 4)), f"Got {lam81}"
    # Verify exact cubic minimal polynomial 256*lam^3 - 62523*lam^2 + 6912*lam + 6912 == 0
    lam81_2 = cub_mul(lam81, lam81)
    lam81_3 = cub_mul(lam81_2, lam81)
    mp81 = cub_add(
        cub_scale(256, lam81_3),
        cub_add(cub_scale(-62523, lam81_2), cub_add(cub_scale(6912, lam81), (Fraction(6912), Fraction(0), Fraction(0)))),
    )
    assert mp81 == (Fraction(0), Fraction(0), Fraction(0))
    # Verify sign-change bracket for u* in (10937978/10^8, 10937979/10^8) and lam81 in (39269924/10^8, 39269925/10^8)
    u_lo = Fraction(10937978, 100000000)
    u_hi = Fraction(10937979, 100000000)
    assert (8 * u_lo**3 - 27 * u_lo**2 + 12 * u_lo - 1) < 0 < (8 * u_hi**3 - 27 * u_hi**2 + 12 * u_hi - 1)
    l_lo = Fraction(39269924, 100000000)
    l_hi = Fraction(39269925, 100000000)
    p_lam = lambda z: 256 * z**3 - 62523 * z**2 + 6912 * z + 6912
    assert p_lam(l_lo) > 0 > p_lam(l_hi)

    # Explicit r = 3 multi-parity obstruction witness in Q_3:
    # E(3; 1, 1, 1) = {(0,0,0)} has 3 parity blocks of size 1. At v0 = (1,0,0) (parities (1,0,0)),
    # A = {0} (since flipping bit 0 gives (0,0,0) in S), B = {1, 2}, and the ONLY weight-2 flip
    # in B is (1,1,1) NOT in S -> G_B is empty, losing the distinction between block 2 and block 3!
    S_r3 = 1 << 0  # {(0,0,0)} in Q_3
    v0 = 1 << 0    # (1,0,0) not in S
    adj_r3 = build_local_graph_masks(3, S_r3, v0)
    assert adj_r3 == [0b110, 0b001, 0b001]  # K_{1,2} (misses edge {1,2} of K_{1,1,1} = K_3!)
    print("[6/6] PASS: Exact rational & Q(sqrt(10))/Q(sqrt(5)) Table 1 certification + r=3 obstruction witness")


def main() -> None:
    check_1_ast_audit()
    check_2_exhaustive_q4()
    check_3_exhaustive_graphs()
    check_4_vandermonde_partitions()
    check_5_higher_cubes_and_adversarial()
    check_6_algebraic_and_boundaries()
    print("ALL 6/6 ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()
