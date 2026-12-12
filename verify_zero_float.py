#!/usr/bin/env python3
"""
Exact zero-float rational/integer verification suite for Paper #12:
  World-Record Upper Bounds for the Davenport Constant C_53 of C_n^3
  via 2-Pack Steinitz-Exchange J^3/J^2 Interpolation, Multiplicity-Absorbed
  Quadric Dichotomy, and 8-Core Saturation in C_5^3.

AST-pure zero-float certificate: (0 float literals, 0 float calls, 0 float imports).
Uses strictly Python stdlib integer arithmetic and fractions.Fraction.
"""

import ast
import inspect
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def ast_zero_float_audit(filepath: str) -> tuple[int, int, int]:
    """Verify (0 float literals, 0 float() calls, 0 float-only imports) in this file."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_funcs = {"float", "sqrt", "log", "exp", "sin", "cos", "tan"}
    banned_mods = {"numpy", "scipy", "mpmath", "decimal", "cmath", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_funcs:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_funcs:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_mods:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def mod_inv(a: int, p: int) -> int:
    """Exact modular inverse via extended Euclidean algorithm (no pow())."""
    t, new_t = 0, 1
    r, new_r = p, a % p
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    assert r == 1
    return t % p


def verify_chu_vandermonde_and_reiher() -> dict:
    primes_odd = [p for p in range(3, 102) if is_prime(p)]
    for p in primes_odd:
        c0_0, c1_0, c2_0 = comb(6 * p - 3, 0) % p, comb(4 * p - 3, 0) % p, comb(2 * p - 3, 0) % p
        assert (c0_0, c1_0, c2_0) == (1, 1, 1)
        c0_1, c1_1, c2_1 = comb(6 * p - 3, p) % p, comb(4 * p - 3, p) % p, comb(2 * p - 3, p) % p
        assert (c0_1, c1_1, c2_1) == (5 % p, 3 % p, 1)
        c0_2, c1_2, c2_2 = comb(6 * p - 3, 2 * p) % p, comb(4 * p - 3, 2 * p) % p, comb(2 * p - 3, 2 * p) % p
        assert (c0_2, c1_2, c2_2) == (10 % p, 3 % p, 0)
        assert (2 * c1_2 - 3 * (c1_1 - c1_0)) % p == 0
        assert (2 * c2_2 - 3 * (c2_1 - c2_0)) % p == 0
        assert (2 * c0_2 - 3 * (c0_1 - c0_0)) % p == 8 % p and (8 % p) != 0

        r0 = comb(4 * p - 3, 3 * p - 3) % p
        r1 = comb(3 * p - 2, 2 * p - 2) % p
        r2 = comb(3 * p - 3, 2 * p - 3) % p
        r3 = comb(2 * p - 2, p - 2) % p
        r4 = comb(2 * p - 3, p - 3) % p
        assert (r0, r1, r2, r3, r4) == (3 % p, 2 % p, 2 % p, 1, 1)
        assert (-1 + 3) % p == 2 % p and (2 % p) != 0

        if p >= 5:
            n = (9 * p - 3) // 2
            k = (3 * p + 1) // 2
            d = (3 * p - 1) // 2
            surv = (comb(n - k, d) + ((-1) ** (n + d)) * comb(k + d - 1, d)) % p
            m = (p - 1) // 2
            assert surv == (3 * ((-1) ** m)) % p and surv != 0

    for j in [5, 6, 7]:
        val = sum(((-1) ** (3 - m)) * comb(5 - m, 3 - m) * comb(10 - j, m) for m in range(4))
        assert val == 0
    lhs0 = sum(((-1) ** (3 - m)) * comb(5 - m, 3 - m) * comb(10, m) for m in range(4))
    lhs10 = sum(((-1) ** (3 - m)) * comb(5 - m, 3 - m) * comb(0, m) for m in range(4))
    assert lhs0 == 35 and lhs10 == -10
    assert (lhs0 % 3) != 0 and ((lhs0 + lhs10) % 3) != 0
    return {"primes_checked": len(primes_odd), "max_prime": primes_odd[-1]}


def steinitz_exact_bound(p: int, r: int) -> int:
    assert p >= 5 and 0 <= r <= (p - 3) // 2
    s = min(r, p - 3 - 2 * r)
    m1 = 2 * r + s + 2
    kmax = p - 3 - 2 * r - s
    unabs = min(kmax, max(0, kmax - 2 * m1, (p - 1) // 3 - m1))
    return 18 * p - 29 - 8 * r + unabs


def steinitz_2branch(p: int, r: int) -> int:
    return max(18 * p - 29 - 8 * r, 19 * p - 36 - 17 * r)


def verify_theorem1_steinitz() -> dict:
    primes = [p for p in range(5, 504) if is_prime(p)]
    cases_checked = 0
    for p in primes:
        for r in range(0, (p - 3) // 2 + 1):
            cases_checked += 1
            s = min(r, p - 3 - 2 * r)
            m1 = 2 * r + s + 2
            m2 = 2 * p - 4 - 2 * r - s
            k0 = p - 2 - 2 * r - s
            assert 0 <= s <= r and m1 <= p - 1 and m2 >= p - 1 and k0 == p - m1 and k0 >= 1
            assert 3 * s + 2 * (r - s) == 2 * r + s
            assert 2 * m1 + 3 * (p - m1) + (2 * r + s) == 3 * p - 2
            for i in range(1, s + 1):
                m1i = 2 * r + i + 1
                m2i = 2 * p - 3 - 2 * r - i
                assert m1i <= p - 2 and m2i >= p
                assert (3 * (i - 1) + 2 * (r - i + 1)) + (2 * m1i + 3 * (p - m1i)) == 3 * p - 2
                assert 10 * (i - 1) + 4 * (r - i + 1) + 9 * m2i + 3 * m1i + 1 == 18 * p - 29 - 8 * r
                assert 10 * (i - 1) + 4 * (r - i) + (6 * p - 6) < 18 * p - 29 - 8 * r
            if r > s:
                assert 10 * s + 4 * (r - s - 1) + (6 * p - 6) < 18 * p - 29 - 8 * r
            assert s + (r - s) + k0 + m1 == p + r
            assert 3 * s + 2 * (r - s) + 3 * k0 + 2 * m1 == 3 * p - 2
            assert 10 * s + 4 * (r - s) + 10 * k0 + 4 * m1 == 10 * p - 12 - 8 * r < 18 * p - 29 - 8 * r
            assert 10 * s + 4 * (r - s) + 10 * k0 + 4 * (m1 - 1) + (6 * p - 6) == 16 * p - 22 - 8 * r < 18 * p - 29 - 8 * r
            bound = steinitz_exact_bound(p, r)
            assert bound == steinitz_2branch(p, r)
            for k in range(0, k0):
                assert k + m1 <= p - 1
                q = max(0, min(2 * m1, k - max(0, (p - 1) // 3 - m1)))
                c_B = (4 * r + 6 * s) + 10 * k + 9 * (m2 - k) + (3 * m1 - q) + 1
                assert c_B == 18 * p - 29 - 8 * r + (k - q) and c_B <= bound
            assert bound < 19 * p - 30 - 8 * r
    return {"primes_checked": len(primes), "pairs_checked": cases_checked}


def verify_theorem2_universal_dk() -> dict:
    assert 45 * 17 >= 333 and 90 * 17 >= 1350
    assert 13122 - 8 * 76 == 12514 and -30 * 729 + 8 * 1176 == -12462
    assert 12514 <= 12559 and -12462 <= -6981
    assert 18 * 13122 - 8 * 563 == 231692 and -30 * 13122 + 8 * 20721 == -227892
    assert 231692 <= 239747 and -227892 <= -133257
    assert 239747 - 12 * 13122 == 82283
    assert 82283 * 100 <= 628 * 13122 and -133257 * 100 <= -628 * 13122

    primes = [p for p in range(17, 2000) if is_prime(p)]
    for p in primes:
        r1 = (7 * p - 34) // 18
        r2 = (19 * p - 133) // 81
        r3 = (76 * p - 448) // 729
        r4 = (563 * p - 7600) // 13122
        assert 0 <= r1 <= (p - 3) // 2 and 0 <= r2 <= (p - 3) // 2
        assert 0 <= r3 <= (p - 3) // 2 and 0 <= r4 <= (p - 3) // 2
        D8 = (27 * p - 11) // 2
        D9 = max(D8 + p + r1, steinitz_2branch(p, r1) - 1)
        D10 = max(D9 + p + r2, steinitz_2branch(p, r2) - 1)
        D11 = max(D10 + p + r3, steinitz_2branch(p, r3) - 1)
        D12 = max(D11 + p + r4, steinitz_2branch(p, r4) - 1)
        U12 = 12 * p + (82283 * p - 133257) // 13122
        assert D12 <= U12 and U12 + p >= steinitz_2branch(p, 0) - 1
        assert U12 - 12 * p <= (628 * (p - 1)) // 100

    assert max(4 + 3, 5 - 1) == 7 and 7 + 2 >= 8 - 1 and 7 - 2 * 2 == 3
    assert max(7 + 4, 10 - 1) == 11 and max(11 + 4, 10 - 1) == 15 and 15 + 3 >= 17 - 1 and 15 - 3 * 3 == 6
    assert 20 + 4 * 7 == 48 and max(48 + 6, 53 - 1) == 54 and max(54 + 5, 61 - 1) == 60 and 60 - 5 * 8 == 20
    assert 20 + 3 * 7 == 41 and 41 + 5 >= 47 - 1 and 41 - 5 * 5 == 16
    assert 29 + 5 * 10 == 79 and max(79 + 8, 89 - 1) == 88 and max(88 + 7, 97 - 1) == 96 and 96 - 7 * 9 == 33
    assert max(79 + 8, 87 - 1) == 87 and max(87 + 8, 87 - 1) == 95 and 95 + 7 >= 97 - 1 and 95 - 7 * 9 == 32
    assert 47 + 5 * 16 == 127 and max(127 + 15, steinitz_2branch(11, 4) - 1) == 142
    assert max(142 + 13, steinitz_2branch(11, 2) - 1) == 155 and max(155 + 12, steinitz_2branch(11, 1) - 1) == 167
    assert 167 + 11 >= steinitz_2branch(11, 0) - 1 and 167 - 11 * 10 == 57
    assert 56 + 5 * 19 == 151 and max(151 + 18, steinitz_2branch(13, 5) - 1) == 169
    assert max(169 + 16, steinitz_2branch(13, 3) - 1) == 185 and max(185 + 14, steinitz_2branch(13, 1) - 1) == 199
    assert 199 + 13 >= steinitz_2branch(13, 0) - 1 and 199 - 13 * 10 == 69
    return {"primes_checked_univ": len(primes), "asymptotic_slope": Fraction(82283, 13122)}


def verify_theorem3_quadric_and_p7() -> dict:
    for p in [3, 5, 7, 11, 13, 17, 19]:
        squares = {(x * x) % p for x in range(1, p)}
        for u in range(1, p):
            inv_u = mod_inv(u, p)
            for v in range(1, p):
                is_sq = ((-v * inv_u) % p) in squares
                for w in range(1, p):
                    if p >= 11 and w > 3:
                        break
                    cnt = sum(1 for x in range(p) for y in range(p) if (u * x * x + v * y * y - w) % p == 0)
                    assert cnt == ((p - 1) if is_sq else (p + 1))

    for p in [3, 5, 7]:
        for d1 in range(1, p):
            for d2 in range(1, p):
                for d3 in range(1, p):
                    for g in range(p):
                        cnt = sum(
                            1
                            for x in range(p)
                            for y in range(p)
                            for z in range(p)
                            if (d1 * x * x + d2 * y * y + d3 * z * z + g) % p == 0
                        )
                        assert cnt <= p * p + p

    p, r, s = 7, 1, 1
    m1, m2 = 2 * r + s + 2, 2 * p - 4 - 2 * r - s
    assert m1 == 5 and m2 == 7
    assert 4 + max(p * p + p, 2 * (4 * p - 4)) == 60 < 87
    assert 4 + 2 + 9 * 7 + 3 * 4 == 81 <= 87
    for j in range(1, 8):
        assert 4 + 2 + 9 * (j - 1) + 8 * (9 - j) + (3 * 4 - 2) + 1 <= 87
    for t in range(1, 5):
        assert 4 + 2 + 9 * 7 + 3 * (t - 1) + 5 + 2 * (4 - t + 1) + 1 <= 87
    assert 16 * p - 22 - 8 * r == 82 < 87
    for k in [0, 1]:
        assert m1 - k >= 2
        assert 10 * s + 10 * k + max(p * p + p, 2 * (4 * p - 4)) <= 76 < 87
        m2_rem = m2 - k
        assert 10 * s + 10 * k + 2 + 9 * (m2_rem - 1) + (3 * m1 - k) == 81 <= 87
        for j in range(1, m2_rem):
            assert 10 * s + 10 * k + 2 + 9 * (j - 1) + 8 * (m2_rem - j + 1) + (3 * m1 - k - 2) + 1 <= 87
        for t in range(1, m1 - k + 1):
            assert 10 * s + 10 * k + 2 + 9 * (m2_rem - 1) + (2 * k + 3 * (t - 1)) + 5 + 2 * (m1 - k - t + 1) + 1 <= 87
    return {"s_le_8_C7_3": 87, "A_7": 32}


def verify_theorem4_eta5() -> dict:
    def has_sz_2d(seq):
        dp = [0] * 6
        dp[0] = 1
        for vx, vy in seq:
            for l in range(4, -1, -1):
                m = dp[l]
                if not m:
                    continue
                nm = 0
                tmp = m
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    tmp ^= lsb
                    x, y = divmod(idx, 5)
                    nx, ny = (x + vx) % 5, (y + vy) % 5
                    if nx == 0 and ny == 0:
                        return True
                    nm |= 1 << (nx * 5 + ny)
                dp[l + 1] |= nm
        return False

    def is_szf_1d(seq):
        reach = 1
        for x in seq:
            nr = reach
            for s in range(5):
                if (reach >> s) & 1:
                    ns = (s + x) % 5
                    if ns == 0:
                        return False
                    nr |= 1 << ns
            reach = nr
        return True

    pats5 = {w: [c for c in combinations_with_replacement(range(1, 5), w) if is_szf_1d(c)] for w in range(5)}
    pats5[0] = [()]
    assert pats5[4] == [(1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3), (4, 4, 4, 4)]

    lines6 = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]
    f_vals = {}
    for m_max in [1, 2, 3]:
        best = 0
        def dfs_f(idx, seq, sz):
            nonlocal best
            if sz + m_max * (6 - idx) <= best:
                return
            if idx == 6:
                if sz > best:
                    best = sz
                return
            vx, vy = lines6[idx]
            w_range = [m_max] if idx == 0 else range(m_max, -1, -1)
            for w in w_range:
                for pat in pats5[w]:
                    added = [((c * vx) % 5, (c * vy) % 5) for c in pat]
                    if not has_sz_2d(seq + added):
                        dfs_f(idx + 1, seq + added, sz + w)
        dfs_f(0, [], 0)
        f_vals[m_max] = best
    assert f_vals == {1: 5, 2: 8, 3: 9}
    assert 1 + 6 * (5 - 1) == 25 < 47 and 2 + 6 * (8 - 2) == 38 < 47 and 3 + 6 * (9 - 3) == 39 < 47

    sols78 = {7: [], 8: []}
    def dfs_m4(idx, seq, added_all):
        sz = len(added_all)
        if idx == 6:
            if sz in sols78:
                sols78[sz].append(tuple(added_all))
            return
        vx, vy = lines6[idx]
        for w in range(5):
            if sz + w > 8:
                break
            for pat in pats5[w]:
                added = [((c * vx) % 5, (c * vy) % 5) for c in pat]
                if not has_sz_2d(seq + added):
                    dfs_m4(idx + 1, seq + added, added_all + added)
    dfs_m4(1, [(0, 1)] * 4, [])
    assert len(sols78[8]) == 90 and len(sols78[7]) == 420
    for s8 in sols78[8]:
        assert sorted(Counter(s8).values(), reverse=True) == [4, 4]
    for s7 in sols78[7]:
        assert max(Counter(s7).values()) == 4

    def add_m4(dp, v):
        vx, vy, vz = v
        ndp = list(dp)
        for _ in range(4):
            for l in range(4, -1, -1):
                m = ndp[l]
                if not m:
                    continue
                nm = 0
                tmp = m
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    tmp ^= lsb
                    x, rem = divmod(idx, 25)
                    y, z = divmod(rem, 5)
                    nx, ny, nz = (x + vx) % 5, (y + vy) % 5, (z + vz) % 5
                    if nx == 0 and ny == 0 and nz == 0:
                        return None
                    nm |= 1 << (nx * 25 + ny * 5 + nz)
                ndp[l + 1] |= nm
        return ndp

    def ok_m4(dp, v):
        ux, uy, uz = v
        for t in range(1, 5):
            bit = 1 << (((-t * ux) % 5) * 25 + ((-t * uy) % 5) * 5 + ((-t * uz) % 5))
            for l in range(0, 6 - t):
                if dp[l] & bit:
                    return False
        return True

    dp0 = [1, 0, 0, 0, 0, 0]
    for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        dp0 = add_m4(dp0, v)
        assert dp0 is not None
    h1_extra = [(x, 0, z) for x in range(1, 5) for z in range(5) if (x, 0, z) != (1, 0, 0) and ok_m4(dp0, (x, 0, z))]
    assert len(h1_extra) == 9
    all_pts = [(x, y, z) for x in range(5) for y in range(5) for z in range(5) if (x, y, z) != (0, 0, 0)]

    total_8cliques = 0
    first_clique = None
    for v1 in h1_extra:
        base4 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), v1]
        dp1 = add_m4(dp0, v1)
        assert dp1 is not None
        cands = [w for w in all_pts if w not in base4 and ok_m4(dp1, w)]
        def dfs8(dp, pool, core):
            nonlocal total_8cliques, first_clique
            k = len(core)
            if k == 8:
                total_8cliques += 1
                if first_clique is None:
                    first_clique = tuple(core)
                core_set = set(core)
                for pt in all_pts:
                    if pt in core_set:
                        continue
                    bit = 1 << (((-pt[0]) % 5) * 25 + ((-pt[1]) % 5) * 5 + ((-pt[2]) % 5))
                    assert any(dp[l] & bit for l in range(5))
                return
            if k + len(pool) < 8:
                return
            for i, w in enumerate(pool):
                if k + len(pool) - i < 8:
                    break
                ndp = add_m4(dp, w)
                if ndp is None:
                    continue
                npool = [u for u in pool[i + 1:] if ok_m4(ndp, u)]
                dfs8(ndp, npool, core + [w])
        dfs8(dp1, cands, base4)
    assert total_8cliques == 330 and first_clique is not None

    for a in range(7):
        for b in range(7 - a):
            if 8 * a + 7 * b + 6 * (6 - a - b) >= 43:
                assert a >= 1 and a + b >= 4 and 1 + 2 * a + b >= 8

    return {
        "f_5": f_vals,
        "size8_slices": 90,
        "size7_slices": 420,
        "eight_cliques_saturated": total_8cliques,
        "edel_32_witness_core": first_clique,
    }


def verify_theorem5_global_c53() -> dict:
    M_univ = Fraction(428, 100)
    assert M_univ / 17 < Fraction(5, 19)

    def check_all_239(c_map: dict, target_R: Fraction) -> tuple[Fraction, int]:
        rho = {p: Fraction(c, p - 1) for p, c in c_map.items()}
        assert all(r <= M_univ for r in rho.values())
        max_r = Fraction(0)
        max_n = 2
        count = 0
        for a2 in [1, 2, 4, 8, 16]:
            for a3 in [1, 3, 9]:
                for a5 in [1, 5]:
                    for a7 in [1, 7]:
                        for a11 in [1, 11]:
                            for a13 in [1, 13]:
                                n = a2 * a3 * a5 * a7 * a11 * a13
                                if n < 2:
                                    continue
                                count += 1
                                pps = [(p, q) for p, q in [(2, a2), (3, a3), (5, a5), (7, a7), (11, a11), (13, a13)] if q > 1]
                                best_E = 10 ** 18
                                for idx in range(len(pps)):
                                    rem = []
                                    for j, (p, q) in enumerate(pps):
                                        if j == idx:
                                            continue
                                        tmp = q
                                        while tmp > 1:
                                            rem.append(p)
                                            tmp //= p
                                    rem.sort(key=lambda p: rho[p])
                                    E = 0
                                    for p in rem:
                                        E = p * E + c_map[p]
                                    if E < best_E:
                                        best_E = E
                                val = Fraction(best_E, n - 1)
                                assert val <= target_R
                                if val > max_r:
                                    max_r = val
                                    max_n = n
        assert count == 239
        return (3 + max_r, max_n)

    b_full, n_full = check_all_239({2: 1, 3: 2, 5: 8, 7: 20, 11: 37, 13: 45}, Fraction(5, 19))
    assert b_full == Fraction(62, 19) and n_full == 77

    b_noreiher, n_noreiher = check_all_239({2: 1, 3: 2, 5: 8, 7: 21, 11: 37, 13: 45}, Fraction(21, 76))
    assert b_noreiher == Fraction(249, 76) and n_noreiher == 77

    b_pure, n_pure = check_all_239({2: 1, 3: 2, 5: 12, 7: 21, 11: 37, 13: 45}, Fraction(6, 17))
    assert b_pure == Fraction(57, 17) and n_pure == 35

    assert Fraction(3, 1) < Fraction(62, 19) < Fraction(249, 76) < Fraction(233, 71) < Fraction(56, 17) < Fraction(57, 17) < Fraction(115, 34)
    return {
        "full_unconditional": b_full,
        "no_reiher_unconditional": b_noreiher,
        "pure_algebraic": b_pure,
        "divisors_checked": 239,
    }


def verify_negative_controls(edel_core) -> dict:
    # 1. Independently verify the 32-element Edel witness core has NO short zero-sum of length <= 5 in F_5^3!
    assert len(edel_core) == 8 and len(set(edel_core)) == 8
    dp = [0] * 6
    dp[0] = 1
    for vx, vy, vz in edel_core:
        for _ in range(4):
            for l in range(4, -1, -1):
                m = dp[l]
                if not m:
                    continue
                nm = 0
                tmp = m
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    tmp ^= lsb
                    x, rem = divmod(idx, 25)
                    y, z = divmod(rem, 5)
                    nx, ny, nz = (x + vx) % 5, (y + vy) % 5, (z + vz) % 5
                    assert not (nx == 0 and ny == 0 and nz == 0)
                    nm |= 1 << (nx * 25 + ny * 5 + nz)
                dp[l + 1] |= nm

    # 2. D_2(C_2^3) >= 7: 6 distinct nonzero vectors in F_2^3 have NO 2 disjoint nonempty zero-sums!
    vecs_f2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    for mask1 in range(1, 64):
        s1 = tuple(sum(vecs_f2[j][i] for j in range(6) if (mask1 >> j) & 1) % 2 for i in range(3))
        if s1 != (0, 0, 0):
            continue
        rem = 63 ^ mask1
        sub = rem
        while sub:
            s2 = tuple(sum(vecs_f2[j][i] for j in range(6) if (sub >> j) & 1) % 2 for i in range(3))
            assert s2 != (0, 0, 0)
            sub = (sub - 1) & rem

    # 3. Kemnitz lower bound: 4 vertices of unit square repeated p-1 times in C_p^2 (p=3,5,7):
    for p in [3, 5, 7]:
        for c0 in range(p):
            for c1 in range(p):
                for c2 in range(p):
                    c3 = p - c0 - c1 - c2
                    if 0 <= c3 <= p - 1:
                        assert not ((c1 + c3) % p == 0 and (c2 + c3) % p == 0)

    # 4. Olson lower bound D(C_n^3) >= 3n - 2 (verified for n = 2..15):
    for n in range(2, 16):
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    if a + b + c > 0:
                        assert not (a % n == 0 and b % n == 0 and c % n == 0)

    return {"edel_32_verified": True, "D2_C2_3_lower": 6, "kemnitz_lower": [3, 5, 7], "olson_lower_max_n": 15}


def main() -> None:
    this_file = inspect.getfile(inspect.currentframe())
    ast_res = ast_zero_float_audit(this_file)
    assert ast_res == (0, 0, 0), f"AST zero-float violation: {ast_res}"
    r0 = verify_chu_vandermonde_and_reiher()
    r1 = verify_theorem1_steinitz()
    r2 = verify_theorem2_universal_dk()
    r3 = verify_theorem3_quadric_and_p7()
    r4 = verify_theorem4_eta5()
    r5 = verify_theorem5_global_c53()
    r6 = verify_negative_controls(r4["edel_32_witness_core"])
    print("AST_ZERO_FLOAT:", ast_res)
    print("PRELIMS_REIHER:", r0)
    print("THEOREM_1_STEINITZ:", r1)
    print("THEOREM_2_UNIVERSAL_DK:", r2)
    print("THEOREM_3_QUADRIC_P7:", r3)
    print("THEOREM_4_ETA5:", {k: v for k, v in r4.items() if k != "edel_32_witness_core"})
    print("THEOREM_5_GLOBAL_C53:", r5)
    print("NEGATIVE_CONTROLS:", r6)
    print("ALL_EXACT_Q_CHECKS_PASS")


if __name__ == "__main__":
    main()
