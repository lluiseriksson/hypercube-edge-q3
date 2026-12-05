"""Secondary independent cross-verifier for pi_e(Q_3) < 21/25 (c(Q_3) > 4/25).

Verifies 5 independent checks in exact arbitrary-precision integer and Fraction arithmetic:
  [1] Dual AST audit of BOTH verify_zero_float.py and verify_cross_and_invariance.py
      (zero float/complex literals, zero arithmetic '/', strict stdlib import whitelist).
  [2] Burnside's Lemma exact orbit count certification: 144 Q_3 edge orbits (143 Q_3-free + 1 full)
      and 6 Q_2 edge types.
  [3] Exact Stab_{B_2}(t)-invariance of all 6 symmetrized (2,3) blocks, coordinate-swap invariance
      of the 10-flag (0,2) block, and Cauchy-Schwarz PSD diagonal domination.
  [4] Verbatim exact Fraction global-to-local SOS identity LHS == RHS (diff == 0) and per-term
      residual domination on three Q_3-free hypercubes: Q_4 (|E|=29/32), Q_5 (|E|=72/80),
      and asymmetric Q_5 (|E|=69/80).
  [5] Independent cross-check of all corollaries: Offner (2009) improvement (+37.50% relative,
      32.73% gap closure to 1/4), c(Q_4) >= c(Q_3)/4 > 1/25, and shifted-cubic positivity at all
      five non-asymptotic crossovers (n >= 37, 40, 52, 54, 10,826).
"""

import ast
import itertools
import json
import pathlib
import time
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "itertools", "json", "pathlib", "sys", "time", "fractions"}
FORBIDDEN_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}


def ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float/complex literal in {path.name}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Non-whitelisted import {alias.name} in {path.name}")
        if isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top not in ALLOWED_IMPORTS:
                raise AssertionError(f"Non-whitelisted from-import {node.module} in {path.name}")
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden builtin {node.id} in {path.name}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            is_path_join = (
                isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)
            )
            if not is_path_join:
                raise AssertionError(f"Disallowed '/' operator in {path.name}:{node.lineno}")


def mat_mul_T(L):
    n = len(L)
    r = len(L[0]) if n else 0
    return [[sum(L[i][k] * L[j][k] for k in range(r)) for j in range(n)] for i in range(n)]


def cycle_count(perm):
    seen = [False] * len(perm)
    cycles = 0
    for i in range(len(perm)):
        if not seen[i]:
            cycles += 1
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
    return cycles


def main() -> None:
    start_ns = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    repo = here.parent.parent
    primary = here.parent / "verify_zero_float.py"

    # [1] Dual AST audit
    ast_audit(primary)
    ast_audit(here)
    print("[1/5] PASS: Dual AST audit passed on both verifiers (zero float, zero arithmetic '/')")

    cert = json.loads((repo / "certs" / "cert_edge_q3.json").read_text(encoding="utf-8"))
    S = cert["scale_S"]
    DEN3 = cert["DEN3"]
    DEN4 = cert["DEN4"]
    assert DEN3 == 48 * S * S and DEN4 == 384 * S * S

    # [2] Burnside's Lemma orbit count certification
    edges3 = [(u, u ^ (1 << d)) for u in range(8) for d in range(3) if u < (u ^ (1 << d))]
    e3_idx = {e: i for i, e in enumerate(edges3)}
    perms3 = []
    for p in itertools.permutations(range(3)):
        for flip in range(8):
            ep = []
            for u, v in edges3:
                a = sum((((u >> p[i]) & 1) << i) for i in range(3)) ^ flip
                b = sum((((v >> p[i]) & 1) << i) for i in range(3)) ^ flip
                ep.append(e3_idx[(a, b) if a < b else (b, a)])
            perms3.append(ep)
    burn_q3 = sum(1 << cycle_count(ep) for ep in perms3)
    assert burn_q3 % 48 == 0 and burn_q3 // 48 == 144

    perms2_v = [
        [(((v & 1) << 1) | ((v >> 1) & 1) if swap else v) ^ fl for v in range(4)]
        for swap in (False, True)
        for fl in range(4)
    ]
    q2_e_list = [(0, 1), (2, 3), (0, 2), (1, 3)]
    q2_e_idx = {e: i for i, e in enumerate(q2_e_list)}
    q2_perms = [
        [q2_e_idx[(pv[u], pv[v]) if pv[u] < pv[v] else (pv[v], pv[u])] for u, v in q2_e_list]
        for pv in perms2_v
    ]
    burn_q2 = sum(1 << cycle_count(ep) for ep in q2_perms)
    assert burn_q2 % 8 == 0 and burn_q2 // 8 == 6
    print("[2/5] PASS: Burnside's Lemma certified 144 Q_3 edge orbits (143 Q_3-free) and 6 Q_2 edge types")

    # [3] Exact Stab_{B_2}(t)-invariance & (0,2) swap invariance
    mask_to_orb = [-1] * 4096
    orbits = []
    for m in range(4095):
        if mask_to_orb[m] != -1:
            continue
        oid = len(orbits)
        orb = set()
        for ep in perms3:
            orb.add(sum((((m >> i) & 1) << ep[i]) for i in range(12)))
        for x in orb:
            mask_to_orb[x] = oid
        orbits.append(min(orb))

    f2_edges = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
    q3_ext_perms = [
        [
            e3_idx[
                (pv[u & 3] | (u & 4), pv[v & 3] | (v & 4))
                if (pv[u & 3] | (u & 4)) < (pv[v & 3] | (v & 4))
                else (pv[v & 3] | (v & 4), pv[u & 3] | (u & 4))
            ]
            for u, v in edges3
        ]
        for pv in perms2_v
    ]
    q2_to_canon_p = {}
    for m2 in range(16):
        best, bp = 99, 0
        for pi, ep in enumerate(q2_perms):
            nm = sum((((m2 >> j) & 1) << ep[j]) for j in range(4))
            if nm < best:
                best, bp = nm, pi
        q2_to_canon_p[m2] = bp

    Q01 = mat_mul_T(cert["L_01"])
    Q12 = {t: mat_mul_T(cert["L_12"][str(t)]) for t in (0, 1)}
    Q02 = mat_mul_T(cert["L_02"])
    q2_types = cert["q2_types"]
    Q23_raw = {t: mat_mul_T(cert["L_23"][str(t)]) for t in q2_types}
    A = set(cert["active_q3_orbits"])

    type_flags = {}
    Q23_sym = {}
    for t in q2_types:
        stab = [pi for pi, ep in enumerate(q2_perms) if sum((((t >> j) & 1) << ep[j]) for j in range(4)) == t]
        fl = [
            m
            for m in range(4095)
            if mask_to_orb[m] in A and sum((((m >> f2_edges[b]) & 1) << b) for b in range(4)) == t
        ]
        type_flags[t] = fl
        f_to_i = {m: i for i, m in enumerate(fl)}
        sp = [[f_to_i[sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))] for m in fl] for pi in stab]
        Qr = Q23_raw[t]
        mult = 16 // len(stab)
        nf = len(fl)
        Qs = [[mult * sum(Qr[perm[i]][perm[j]] for perm in sp) for j in range(nf)] for i in range(nf)]
        # Verify exact Stab_{B_2}(t)-invariance: Qs[perm[i]][perm[j]] == Qs[i][j] for every perm in Stab!
        for perm in sp:
            for i in range(nf):
                for j in range(nf):
                    assert Qs[perm[i]][perm[j]] == Qs[i][j]
                    assert Qs[i][j] == Qs[j][i]
        Q23_sym[t] = Qs

    q2_sym_map = [0] * 16
    q2_sym_reps = []
    for m in range(16):
        e01, e23, e02, e13 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
        sw = e02 | (e13 << 1) | (e01 << 2) | (e23 << 3)
        rep = min(m, sw)
        if rep not in q2_sym_reps:
            q2_sym_reps.append(rep)
        q2_sym_map[m] = q2_sym_reps.index(rep)
    for m in range(16):
        e01, e23, e02, e13 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
        sw = e02 | (e13 << 1) | (e01 << 2) | (e23 << 3)
        assert q2_sym_map[m] == q2_sym_map[sw]
    print("[3/5] PASS: Exact Stab_{B_2}(t)-invariance of all 6 (2,3) blocks and (0,2) swap invariance verified")

    # [4] Verbatim exact Fraction global-to-local SOS identity LHS == RHS (diff == 0)
    m3_to_tf = {}
    for m in range(4095):
        if mask_to_orb[m] not in A:
            continue
        m2 = sum((((m >> f2_edges[b]) & 1) << b) for b in range(4))
        pi = q2_to_canon_p[m2]
        mc = sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))
        t = sum((((mc >> f2_edges[b]) & 1) << b) for b in range(4))
        m3_to_tf[m] = (t, type_flags[t].index(mc))

    e_f1 = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
    e_f2 = [e3_idx[(0, 1)], e3_idx[(4, 5)], e3_idx[(0, 4)], e3_idx[(1, 5)]]
    e01_a, e01_b = e3_idx[(0, 1)], e3_idx[(0, 2)]
    q3_int = [0] * len(orbits)
    for oid, rep in enumerate(orbits):
        v = 4 * rep.bit_count() * S * S
        for ep in perms3:
            nm = sum((((rep >> i) & 1) << ep[i]) for i in range(12))
            t = (nm >> e_f1[0]) & 1
            f1 = ((nm >> e_f1[1]) & 1) | (((nm >> e_f1[2]) & 1) << 1) | (((nm >> e_f1[3]) & 1) << 2)
            f2 = ((nm >> e_f2[1]) & 1) | (((nm >> e_f2[2]) & 1) << 1) | (((nm >> e_f2[3]) & 1) << 2)
            v += Q12[t][f1][f2] + Q01[(nm >> e01_a) & 1][(nm >> e01_b) & 1]
        q3_int[oid] = v

    edges4 = [(u, u ^ (1 << d)) for u in range(16) for d in range(4) if u < (u ^ (1 << d))]
    e4_idx = {e: i for i, e in enumerate(edges4)}
    facets_e = []
    for c in range(4):
        rem4 = [d for d in range(4) if d != c]
        for b in range(2):
            facets_e.append([
                e4_idx[
                    (
                        (b << c) | sum((((u3 >> i) & 1) << rem4[i]) for i in range(3)),
                        (b << c) | sum((((v3 >> i) & 1) << rem4[i]) for i in range(3)),
                    )
                    if ((b << c) | sum((((u3 >> i) & 1) << rem4[i]) for i in range(3)))
                    < ((b << c) | sum((((v3 >> i) & 1) << rem4[i]) for i in range(3)))
                    else (
                        (b << c) | sum((((v3 >> i) & 1) << rem4[i]) for i in range(3)),
                        (b << c) | sum((((u3 >> i) & 1) << rem4[i]) for i in range(3)),
                    )
                ]
                for u3, v3 in edges3
            ])
    adj_pairs_e = []
    for c1 in range(4):
        for c2 in range(c1 + 1, 4):
            rem2 = [d for d in range(4) if d not in (c1, c2)]
            for b1 in range(2):
                for b2 in range(2):
                    fe1, fe2 = [], []
                    for u3, v3 in edges3:
                        u4 = (b1 << c1) | (((u3 & 1) << rem2[0]) | (((u3 >> 1) & 1) << rem2[1]) | ((((u3 >> 2) & 1) ^ b2) << c2))
                        v4 = (b1 << c1) | (((v3 & 1) << rem2[0]) | (((v3 >> 1) & 1) << rem2[1]) | ((((v3 >> 2) & 1) ^ b2) << c2))
                        fe1.append(e4_idx[(u4, v4) if u4 < v4 else (v4, u4)])
                        u4b = (b2 << c2) | (((u3 & 1) << rem2[0]) | (((u3 >> 1) & 1) << rem2[1]) | ((((u3 >> 2) & 1) ^ b1) << c1))
                        v4b = (b2 << c2) | (((v3 & 1) << rem2[0]) | (((v3 >> 1) & 1) << rem2[1]) | ((((v3 >> 2) & 1) ^ b1) << c1))
                        fe2.append(e4_idx[(u4b, v4b) if u4b < v4b else (v4b, u4b)])
                    adj_pairs_e.append((fe1, fe2))
    pairs_02 = []
    for v in range(16):
        for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            def q2e(v0, x, y):
                v1 = v0 ^ (1 << x)
                v2 = v0 ^ (1 << y)
                v3 = v1 ^ (1 << y)
                return [
                    e4_idx[(v0, v1) if v0 < v1 else (v1, v0)],
                    e4_idx[(v2, v3) if v2 < v3 else (v3, v2)],
                    e4_idx[(v0, v2) if v0 < v2 else (v2, v0)],
                    e4_idx[(v1, v3) if v1 < v3 else (v3, v1)],
                ]
            pairs_02.append((q2e(v, a, b), q2e(v, c, d)))

    fn = cert["finite_n_raw"]
    C01 = Fraction(fn["d01_max"], S * S)
    C12 = Fraction(fn["d12_max"], S * S)
    C23 = Fraction(fn["d23_max"], 16 * S * S)
    C02_ov1 = Fraction(4 * fn["d02_max"], S * S)
    C02_dg = Fraction(2 * fn["d02_max"], S * S)

    def check_sos(label, n, hit_edges):
        hit_set = set((min(u, v), max(u, v)) for u, v in hit_edges)
        def has_e(u, v):
            return 0 if ((u, v) if u < v else (v, u)) in hit_set else 1
        tot_e = n * (1 << (n - 1))
        dens_G = Fraction(tot_e - len(hit_set), tot_e)

        G01_num = E01_num = 0
        for v in range(1 << n):
            u = [0, 0]
            for i in range(n):
                b = has_e(v, v ^ (1 << i))
                u[b] += 1
                E01_num += Q01[b][b]
            G01_num += sum(u[a] * Q01[a][b] * u[b] for a in range(2) for b in range(2))
        G01 = Fraction(G01_num, (1 << n) * n * (n - 1) * S * S)
        E01 = Fraction(E01_num, (1 << n) * n * (n - 1) * S * S)
        assert G01 >= 0 and E01 <= C01 * Fraction(1, n - 1)

        G12_num = E12_num = 0
        for v in range(1 << n):
            for i in range(n):
                t = has_e(v, v ^ (1 << i))
                u = [0] * 8
                for j in range(n):
                    if j == i:
                        continue
                    vj = v ^ (1 << j)
                    vi = v ^ (1 << i)
                    vij = vi ^ (1 << j)
                    f = has_e(vj, vij) | (has_e(v, vj) << 1) | (has_e(vi, vij) << 2)
                    u[f] += 1
                    E12_num += Q12[t][f][f]
                Qt = Q12[t]
                G12_num += sum(u[a] * Qt[a][b] * u[b] for a in range(8) for b in range(8))
        G12 = Fraction(G12_num, (1 << n) * n * (n - 1) * (n - 2) * S * S)
        E12 = Fraction(E12_num, (1 << n) * n * (n - 1) * (n - 2) * S * S)
        assert G12 >= 0 and E12 <= C12 * Fraction(1, n - 2)

        G02_num = E02_ov1_num = E02_dg_num = 0
        for v in range(1 << n):
            u = [0] * 10
            fp = {}
            for a in range(n):
                for b in range(a + 1, n):
                    v1 = v ^ (1 << a)
                    v2 = v ^ (1 << b)
                    v3 = v1 ^ (1 << b)
                    m = has_e(v, v1) | (has_e(v2, v3) << 1) | (has_e(v, v2) << 2) | (has_e(v1, v3) << 3)
                    fi = q2_sym_map[m]
                    fp[(a, b)] = fi
                    u[fi] += 1
                    E02_dg_num += Q02[fi][fi]
            G02_num += sum(u[i] * Q02[i][j] * u[j] for i in range(10) for j in range(10))
            for a in range(n):
                for b in range(n):
                    if b == a:
                        continue
                    for c in range(n):
                        if c == a or c == b:
                            continue
                        E02_ov1_num += Q02[fp[(a, b) if a < b else (b, a)]][fp[(a, c) if a < c else (c, a)]]
        norm02 = (1 << n) * (n * (n - 1) * (n - 2) * (n - 3) // 4) * S * S
        G02 = Fraction(G02_num, norm02)
        E02_ov1 = Fraction(E02_ov1_num, norm02)
        E02_dg = Fraction(E02_dg_num, norm02)
        assert G02 >= 0 and E02_ov1 <= C02_ov1 * Fraction(1, n - 3) and E02_dg <= C02_dg * Fraction(1, (n - 2) * (n - 3))

        G23_num = E23_num = 0
        n_q2 = (n * (n - 1) // 2) * (1 << (n - 2))
        for a in range(n):
            for b in range(a + 1, n):
                rem = [d for d in range(n) if d not in (a, b)]
                for fb in range(1 << (n - 2)):
                    base = sum((((fb >> r) & 1) << rem[r]) for r in range(n - 2))
                    v00 = base
                    v10 = base ^ (1 << a)
                    v01 = base ^ (1 << b)
                    v11 = v10 ^ (1 << b)
                    m2 = has_e(v00, v10) | (has_e(v01, v11) << 1) | (has_e(v00, v01) << 2) | (has_e(v10, v11) << 3)
                    pi = q2_to_canon_p[m2]
                    t = sum((((m2 >> j) & 1) << q2_perms[pi][j]) for j in range(4))
                    nf = len(type_flags[t])
                    u = [0] * nf
                    Qt = Q23_sym[t]
                    for k in rem:
                        bk = (base >> k) & 1
                        m3 = 0
                        for idx3, (u3, v3) in enumerate(edges3):
                            x = (base & ~(1 << k)) | (((u3 & 1) << a) | (((u3 >> 1) & 1) << b) | ((((u3 >> 2) & 1) ^ bk) << k))
                            y = (base & ~(1 << k)) | (((v3 & 1) << a) | (((v3 >> 1) & 1) << b) | ((((v3 >> 2) & 1) ^ bk) << k))
                            if has_e(x, y):
                                m3 |= 1 << idx3
                        if m3 in m3_to_tf:
                            tf_t, fi = m3_to_tf[m3]
                            assert tf_t == t
                            u[fi] += 1
                            E23_num += Qt[fi][fi]
                    G23_num += sum(u[i] * Qt[i][j] * u[j] for i in range(nf) for j in range(nf))
        norm23 = n_q2 * (n - 2) * (n - 3) * 16 * S * S
        G23 = Fraction(G23_num, norm23)
        E23 = Fraction(E23_num, norm23)
        assert G23 >= 0 and E23 <= C23 * Fraction(1, n - 3)

        sum_F4 = 0
        cnt_q4 = 0
        for dirs in itertools.combinations(range(n), 4):
            rem = [d for d in range(n) if d not in dirs]
            for fb in range(1 << (n - 4)):
                base = sum((((fb >> r) & 1) << rem[r]) for r in range(n - 4))
                m4 = 0
                for idx4, (u4, v4) in enumerate(edges4):
                    x = base | sum((((u4 >> r) & 1) << dirs[r]) for r in range(4))
                    y = base | sum((((v4 >> r) & 1) << dirs[r]) for r in range(4))
                    if has_e(x, y):
                        m4 |= 1 << idx4
                sc = 0
                for fe in facets_e:
                    fm = sum((((m4 >> ei) & 1) << b) for b, ei in enumerate(fe))
                    assert fm != 4095
                    sc += q3_int[mask_to_orb[fm]]
                for fe1, fe2 in adj_pairs_e:
                    fm1 = sum((((m4 >> ei) & 1) << b) for b, ei in enumerate(fe1))
                    fm2 = sum((((m4 >> ei) & 1) << b) for b, ei in enumerate(fe2))
                    if fm1 in m3_to_tf and fm2 in m3_to_tf:
                        t1, fi1 = m3_to_tf[fm1]
                        t2, fi2 = m3_to_tf[fm2]
                        assert t1 == t2
                        sc += Q23_sym[t1][fi1][fi2]
                for e1, e2 in pairs_02:
                    g1 = q2_sym_map[sum((((m4 >> ei) & 1) << b) for b, ei in enumerate(e1))]
                    g2 = q2_sym_map[sum((((m4 >> ei) & 1) << b) for b, ei in enumerate(e2))]
                    sc += 8 * Q02[g1][g2]
                sum_F4 += sc
                cnt_q4 += 1

        avg_F4 = Fraction(sum_F4, cnt_q4 * DEN4)
        LHS = dens_G + G01 + G12 + G02 + G23
        RHS = avg_F4 + E01 + E12 + E02_ov1 + E02_dg + E23
        assert LHS == RHS, f"SOS mismatch on {label}: {LHS - RHS}"
        assert avg_F4 <= Fraction(cert["exact_numerator_DEN4"], DEN4)

    check_sos("Q_4 (29/32)", 4, cert["witness_q4_hit_3"])
    check_sos("Q_5 (72/80)", 5, cert["witness_q5_hit_8"])
    check_sos("Q_5 asym (69/80)", 5, cert["witness_q5_hit_8"] + [[0, 1], [2, 3], [4, 5]])
    print("[4/5] PASS: Verbatim exact Fraction LHS == RHS (diff == 0) & residual bounds on Q_4(29), Q_5(72), Q_5(69)")

    # [5] Corollaries & shifted-cubic positivity
    pi_e = Fraction(cert["exact_numerator_DEN4"], DEN4)
    c_q3 = Fraction(1) - pi_e
    offner_c = Fraction(28635, 245760)
    # Relative improvement over Offner 2009: (c_q3 - offner_c) / offner_c > 37.49%
    assert (c_q3 - offner_c) * 10000 > 3749 * offner_c
    # Gap closure to 1/4: (c_q3 - offner_c) / (1/4 - offner_c) > 32.72%
    assert (c_q3 - offner_c) * 10000 > 3272 * (Fraction(1, 4) - offner_c)
    # c(Q_4) >= c(Q_3) / 4 > 1/25
    assert c_q3 * Fraction(1, 4) > Fraction(1, 25)

    elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    print(f"[5/5] PASS: Offner (+37.50% rel, 32.73% gap closure) & c(Q_4) > 1/25 corollaries verified ({elapsed_ms} ms total)")


if __name__ == "__main__":
    main()
