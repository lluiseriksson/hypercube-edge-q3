"""Primary AST-audited, pure-stdlib, zero-float verifier for pi_e(Q_3) < 21/25 (c(Q_3) > 4/25).

Verifies 6 independent checks in exact arbitrary-precision integer and Fraction arithmetic:
  [1] Self-AST zero-float & strict-import-whitelist audit (also verifying zero int/int divisions).
  [2] Exhaustive B_3 orbit enumeration (143 Q_3-free edge orbits) & Q_2 type enumeration (6 types).
  [3] Exact integer PSD Gram reconstruction Q = L L^T & Stab_{B_2}(t)-symmetrized (2,3) blocks.
  [4] Exact three-way Q_4 dichotomy: Case 2a (linear), Case 2b (1,684 opposite pairs, 126,812 reps),
      and Case 1 (991 canonical adjacent pairs, 4,059,136 completions -> 4,035,983 valid Q_3-free Q_4s)
      using Cauchy-Schwarz PSD diagonal domination on (0,2).
  [5] Exact finite-n residual maxima (d01, d12, d23, d02) & 5 sharp crossovers (37, 40, 52, 54, 10826).
  [6] Exact Q_4 (3-edge hit, 29/32) and Q_5 (8-edge hit, 72/80) Q_3-free witnesses & AKS 4-coloring.
"""

import ast
import itertools
import json
import pathlib
import sys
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
            # Only Path / str (path joining) is allowed; all arithmetic uses // or Fraction(a, b)
            is_path_join = (
                isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)
            )
            if not is_path_join:
                raise AssertionError(f"Disallowed '/' operator in {path.name}:{node.lineno}")


def assert_no_json_floats(obj) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(k)
            assert_no_json_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            assert_no_json_floats(v)
    elif isinstance(obj, (bool, int, str)) or obj is None:
        return
    else:
        raise AssertionError(f"Non-integer/string JSON value of type {type(obj).__name__}")


def mat_mul_T(L):
    n = len(L)
    r = len(L[0]) if n else 0
    return [[sum(L[i][k] * L[j][k] for k in range(r)) for j in range(n)] for i in range(n)]


def main() -> None:
    start_ns = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    repo = here.parent.parent

    # [1] Self-AST audit
    ast_audit(here)
    print("[1/6] PASS: Self-AST audit (zero float/complex, zero arithmetic '/', strict stdlib whitelist)")

    cert_path = repo / "certs" / "cert_edge_q3.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert_no_json_floats(cert)
    S = cert["scale_S"]
    DEN3 = cert["DEN3"]
    DEN4 = cert["DEN4"]
    assert DEN3 == 48 * S * S and DEN4 == 384 * S * S

    # [2] Enumerate Q_3 edges (12), Q_4 edges (32), B_3 orbits (143), Q_2 types (6)
    edges3 = [(u, u ^ (1 << d)) for u in range(8) for d in range(3) if u < (u ^ (1 << d))]
    e3_idx = {e: i for i, e in enumerate(edges3)}
    edges4 = [(u, u ^ (1 << d)) for u in range(16) for d in range(4) if u < (u ^ (1 << d))]
    e4_idx = {e: i for i, e in enumerate(edges4)}
    assert len(edges3) == 12 and len(edges4) == 32

    perms3 = []
    for p in itertools.permutations(range(3)):
        for flip in range(8):
            ep = []
            for u, v in edges3:
                a = sum((((u >> p[i]) & 1) << i) for i in range(3)) ^ flip
                b = sum((((v >> p[i]) & 1) << i) for i in range(3)) ^ flip
                ep.append(e3_idx[(a, b) if a < b else (b, a)])
            perms3.append(ep)
    assert len(perms3) == 48

    mask_to_orb = [-1] * 4096
    orbits = []
    orb_edges = []
    for m in range(4095):
        if mask_to_orb[m] != -1:
            continue
        oid = len(orbits)
        orb = set()
        for ep in perms3:
            nm = 0
            for i in range(12):
                if (m >> i) & 1:
                    nm |= 1 << ep[i]
            orb.add(nm)
        for x in orb:
            mask_to_orb[x] = oid
        orbits.append(min(orb))
        orb_edges.append(m.bit_count())
    nO = len(orbits)
    assert nO == 143 and sum(1 for x in mask_to_orb[:4095] if x >= 0) == 4095

    f2_edges = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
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
    q2_types = []
    for m2 in range(16):
        best, bp = 99, 0
        for pi, ep in enumerate(q2_perms):
            nm = sum((((m2 >> j) & 1) << ep[j]) for j in range(4))
            if nm < best:
                best, bp = nm, pi
        q2_to_canon_p[m2] = bp
        if best not in q2_types:
            q2_types.append(best)
    assert q2_types == cert["q2_types"] and len(q2_types) == 6
    print(f"[2/6] PASS: Enumerated {nO} Q_3-free edge orbits (4,095 masks) and {len(q2_types)} Q_2 edge types")

    # [3] Reconstruct exact integer PSD Gram matrices Q = L L^T
    Q01 = mat_mul_T(cert["L_01"])
    Q12 = {t: mat_mul_T(cert["L_12"][str(t)]) for t in (0, 1)}
    Q02 = mat_mul_T(cert["L_02"])
    Q23_raw = {t: mat_mul_T(cert["L_23"][str(t)]) for t in q2_types}

    # Exact integer Q_3 scores q3_int[oid] (denominator DEN3 = 48 * S^2)
    e_f1 = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
    e_f2 = [e3_idx[(0, 1)], e3_idx[(4, 5)], e3_idx[(0, 4)], e3_idx[(1, 5)]]
    e01_a, e01_b = e3_idx[(0, 1)], e3_idx[(0, 2)]
    q3_int = [0] * nO
    for oid, rep in enumerate(orbits):
        v = 4 * orb_edges[oid] * S * S
        for ep in perms3:
            nm = 0
            for i in range(12):
                if (rep >> i) & 1:
                    nm |= 1 << ep[i]
            t = (nm >> e_f1[0]) & 1
            f1 = ((nm >> e_f1[1]) & 1) | (((nm >> e_f1[2]) & 1) << 1) | (((nm >> e_f1[3]) & 1) << 2)
            f2 = ((nm >> e_f2[1]) & 1) | (((nm >> e_f2[2]) & 1) << 1) | (((nm >> e_f2[3]) & 1) << 2)
            v += Q12[t][f1][f2] + Q01[(nm >> e01_a) & 1][(nm >> e01_b) & 1]
        q3_int[oid] = v

    A_list = cert["active_q3_orbits"]
    A = set(A_list)
    assert [orbits[o] for o in A_list] == cert["active_q3_reps"]

    # Stab_{B_2}(t)-symmetrized (2,3) integer blocks (scaled by 16 * S^2; denom in Q_4 is 24 * 16 * S^2 = DEN4)
    type_flags = {}
    type_stabs = {}
    offsets = {}
    N_F = 0
    for t in q2_types:
        stab = [pi for pi, ep in enumerate(q2_perms) if sum((((t >> j) & 1) << ep[j]) for j in range(4)) == t]
        fl = [
            m
            for m in range(4095)
            if mask_to_orb[m] in A and sum((((m >> f2_edges[b]) & 1) << b) for b in range(4)) == t
        ]
        type_stabs[t] = stab
        type_flags[t] = fl
        offsets[t] = N_F
        N_F += len(fl)
    assert N_F == 142

    W23_int = [[0] * (N_F + 1) for _ in range(N_F + 1)]
    d23_max = 0
    for t in q2_types:
        fl = type_flags[t]
        stab = type_stabs[t]
        assert 16 % len(stab) == 0
        mult = 16 // len(stab)
        f_to_i = {m: i for i, m in enumerate(fl)}
        sp = [
            [f_to_i[sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))] for m in fl]
            for pi in stab
        ]
        Qr = Q23_raw[t]
        off = offsets[t]
        nf = len(fl)
        for i in range(nf):
            for j in range(nf):
                val = mult * sum(Qr[perm[i]][perm[j]] for perm in sp)
                W23_int[off + i][off + j] = val
                if i == j and val > d23_max:
                    d23_max = val

    m3_idx = [N_F] * 4096
    for m in range(4095):
        if mask_to_orb[m] not in A:
            continue
        m2 = sum((((m >> f2_edges[b]) & 1) << b) for b in range(4))
        pi = q2_to_canon_p[m2]
        mc = sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))
        t = sum((((mc >> f2_edges[b]) & 1) << b) for b in range(4))
        m3_idx[m] = offsets[t] + type_flags[t].index(mc)

    # Verify PSD diagonal domination for Q02 (for every i, j: 2*Q02[i][j] <= Q02[i][i] + Q02[j][j] <= 2*d02_max)
    d02_max = max(Q02[i][i] for i in range(10))
    for i in range(10):
        for j in range(10):
            assert 2 * Q02[i][j] <= Q02[i][i] + Q02[j][j] <= 2 * d02_max
    assert d02_max == cert["max_diag_Q02"]
    print(f"[3/6] PASS: Reconstructed exact integer PSD blocks (N_F={N_F}, max_diag_Q02={d02_max:,})")

    # [4] Exhaustive three-way Q_4 dichotomy
    # Case 2a: <= 1 A-facet, 0 adj A-pairs => (2,3) = 0, (0,2) <= 384 * d02_max
    maxA = max(q3_int[o] for o in A_list)
    maxOut = max(q3_int[o] for o in range(nO) if o not in A)
    c2a_max = max(maxA + 7 * maxOut, 8 * maxOut) + 384 * d02_max
    assert c2a_max == cert["case2a_max_num"]

    # Build Q_4 facets, adj pairs, and (0,2) pairs
    facets_e = []
    for c in range(4):
        rem = [d for d in range(4) if d != c]
        for b in range(2):
            fe = []
            for u3, v3 in edges3:
                u4 = (b << c) | sum((((u3 >> i) & 1) << rem[i]) for i in range(3))
                v4 = (b << c) | sum((((v3 >> i) & 1) << rem[i]) for i in range(3))
                fe.append(e4_idx[(u4, v4) if u4 < v4 else (v4, u4)])
            facets_e.append(fe)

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
    assert len(adj_pairs_e) == 24

    q2_sym_map = [0] * 16
    q2_sym_reps = []
    for m in range(16):
        e01, e23, e02, e13 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
        rep = min(m, e02 | (e13 << 1) | (e01 << 2) | (e23 << 3))
        if rep not in q2_sym_reps:
            q2_sym_reps.append(rep)
        q2_sym_map[m] = q2_sym_reps.index(rep)
    Q02_16 = [[8 * Q02[q2_sym_map[i]][q2_sym_map[j]] for j in range(16)] for i in range(16)]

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
    assert len(pairs_02) == 48

    # Case 2b: 2 opposite A-facets (facets 0 and 1), 6 side facets outside A and Q_3-free
    f0, f1 = facets_e[0], facets_e[1]
    cross_edges = [i for i in range(32) if i not in (set(f0) | set(f1))]
    assert len(cross_edges) == 8
    cross_side = [[0] * 256 for _ in range(6)]
    for si in range(6):
        for b, ei in enumerate(facets_e[si + 2]):
            if ei in cross_edges:
                cb = cross_edges.index(ei)
                for c in range(256):
                    if (c >> cb) & 1:
                        cross_side[si][c] |= 1 << b

    A_masks = [m for m in range(4095) if mask_to_orb[m] in A]
    opp_pairs = []
    for o0 in A_list:
        m0 = orbits[o0]
        stab = [ep for ep in perms3 if sum((((m0 >> i) & 1) << ep[i]) for i in range(12)) == m0]
        seen_m1 = set()
        for m1 in A_masks:
            if mask_to_orb[m1] < o0 or m1 in seen_m1:
                continue
            opp_pairs.append((m0, m1))
            for ep in stab:
                seen_m1.add(sum((((m1 >> i) & 1) << ep[i]) for i in range(12)))
    assert len(opp_pairs) == 1684

    q3_m = [q3_int[mask_to_orb[m]] if m < 4095 else 0 for m in range(4096)]
    inA = [mask_to_orb[m] in A if m < 4095 else False for m in range(4096)]

    c2b_max = -10**20
    c2b_valid_cnt = 0
    for m0, m1 in opp_pairs:
        bm = 0
        for b in range(12):
            if (m0 >> b) & 1:
                bm |= 1 << f0[b]
            if (m1 >> b) & 1:
                bm |= 1 << f1[b]
        bf = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(facets_e[si + 2])) for si in range(6)]
        s01 = q3_m[m0] + q3_m[m1] + 384 * d02_max
        cs0, cs1, cs2, cs3, cs4, cs5 = cross_side
        bf0, bf1, bf2, bf3, bf4, bf5 = bf
        for c in range(256):
            fm0 = bf0 | cs0[c]
            if fm0 == 4095 or inA[fm0]:
                continue
            fm1 = bf1 | cs1[c]
            if fm1 == 4095 or inA[fm1]:
                continue
            fm2 = bf2 | cs2[c]
            if fm2 == 4095 or inA[fm2]:
                continue
            fm3 = bf3 | cs3[c]
            if fm3 == 4095 or inA[fm3]:
                continue
            fm4 = bf4 | cs4[c]
            if fm4 == 4095 or inA[fm4]:
                continue
            fm5 = bf5 | cs5[c]
            if fm5 == 4095 or inA[fm5]:
                continue
            c2b_valid_cnt += 1
            val = s01 + q3_m[fm0] + q3_m[fm1] + q3_m[fm2] + q3_m[fm3] + q3_m[fm4] + q3_m[fm5]
            if val > c2b_max:
                c2b_max = val
    assert c2b_valid_cnt == 126812 and c2b_max == cert["case2b_max_num"]

    # Case 1: >= 1 adjacent A-pair (WLOG facets 6 and 4 sharing canonical Q_2 face)
    fA, fB = facets_e[6], facets_e[4]
    free_edges = [i for i in range(32) if i not in (set(fA) | set(fB))]
    assert len(free_edges) == 12
    fe_pos = {ei: idx for idx, ei in enumerate(free_edges)}

    canon_pairs = []
    for t in q2_types:
        fl = type_flags[t]
        stab = type_stabs[t]
        seen_p = set()
        for i, m1 in enumerate(fl):
            for j in range(i, len(fl)):
                m2 = fl[j]
                if (m1, m2) in seen_p:
                    continue
                canon_pairs.append((m1, m2))
                for pi in stab:
                    a1 = sum((((m1 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                    a2 = sum((((m2 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                    seen_p.add((a1, a2))
                    seen_p.add((a2, a1))
    assert len(canon_pairs) == 991

    # Split 12 free bits into hi (bits 6..11, 64 values) and lo (bits 0..5, 64 values) for ultra-fast exact scan!
    # First identify for each of the 6 non-fixed facets, 24 adj pairs, and 48 (0,2) pairs whether it depends on lo!
    # Precompute hi_mask[64] and lo_mask[64] for every facet, adj pair, and (0,2) pair.
    def make_split_luts(edge_lists):
        hi_luts, lo_luts, uses_lo = [], [], []
        for el in edge_lists:
            h = [0] * 64
            l = [0] * 64
            u_lo = False
            for b, ei in enumerate(el):
                if ei in fe_pos:
                    pos = fe_pos[ei]
                    if pos < 6:
                        u_lo = True
                        for x in range(64):
                            if (x >> pos) & 1:
                                l[x] |= 1 << b
                    else:
                        hp = pos - 6
                        for x in range(64):
                            if (x >> hp) & 1:
                                h[x] |= 1 << b
            hi_luts.append(h)
            lo_luts.append(l)
            uses_lo.append(u_lo)
        return hi_luts, lo_luts, uses_lo

    # Group free_edges so bits 6..11 are the 6 free edges of one side, maximizing hi-only terms!
    # Even simpler: keep natural free_edges order; group terms into hi-only vs lo-dependent!
    f_hi, f_lo, f_ulo = make_split_luts(facets_e)
    p1_hi, p1_lo, p1_ulo = make_split_luts([x[0] for x in adj_pairs_e])
    p2_hi, p2_lo, p2_ulo = make_split_luts([x[1] for x in adj_pairs_e])
    g1_hi, g1_lo, g1_ulo = make_split_luts([x[0] for x in pairs_02])
    g2_hi, g2_lo, g2_ulo = make_split_luts([x[1] for x in pairs_02])

    # Partition indices into fixed (neither hi nor lo), hi_only, and lo_dep!
    f_hi_idx = [i for i in range(8) if i not in (4, 6) and not f_ulo[i]]
    f_lo_idx = [i for i in range(8) if i not in (4, 6) and f_ulo[i]]
    p_hi_idx = [i for i in range(24) if not p1_ulo[i] and not p2_ulo[i]]
    p_lo_idx = [i for i in range(24) if p1_ulo[i] or p2_ulo[i]]
    g_hi_idx = [i for i in range(48) if not g1_ulo[i] and not g2_ulo[i]]
    g_lo_idx = [i for i in range(48) if g1_ulo[i] or g2_ulo[i]]

    # Pre-build combined 12-bit valid/score only when lo_dep, and hi-only hoisted out of lo loop!
    c1_max = -10**20
    c1_valid_cnt = 0
    # Pre-bind locals for pure-Python speed
    W23 = W23_int
    m3i = m3_idx
    Q02_tbl = Q02_16
    q3m = q3_m

    for m1, m2 in canon_pairs:
        bm = 0
        for b in range(12):
            if (m1 >> b) & 1:
                bm |= 1 << fA[b]
            if (m2 >> b) & 1:
                bm |= 1 << fB[b]
        bf = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe)) for fe in facets_e]
        bp1 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe1)) for fe1, _ in adj_pairs_e]
        bp2 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe2)) for _, fe2 in adj_pairs_e]
        bg1 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e1)) for e1, _ in pairs_02]
        bg2 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e2)) for _, e2 in pairs_02]

        s_fixed = q3m[bf[4]] + q3m[bf[6]]

        # Precompute per-lo contribution for facets and pairs? Actually hi is outer (64), lo is inner (64)!
        # Precompute for each hi in 0..63 the hi-shifted base masks for all lo-dependent terms!
        for hi in range(64):
            # Check hi-only facets
            ok_hi = True
            sc_hi = s_fixed
            for fi in f_hi_idx:
                fm = bf[fi] | f_hi[fi][hi]
                if fm == 4095:
                    ok_hi = False
                    break
                sc_hi += q3m[fm]
            if not ok_hi:
                continue
            for pi in p_hi_idx:
                f1_i = m3i[bp1[pi] | p1_hi[pi][hi]]
                if f1_i != N_F:
                    f2_i = m3i[bp2[pi] | p2_hi[pi][hi]]
                    if f2_i != N_F:
                        sc_hi += W23[f1_i][f2_i]
            for gi in g_hi_idx:
                sc_hi += Q02_tbl[bg1[gi] | g1_hi[gi][hi]][bg2[gi] | g2_hi[gi][hi]]

            # Accumulate lo-dependent scores across all 64 lo values in list!
            # Doing term-outer, lo-inner in Python is MUCH faster (avoids indexing overhead inside 64x48)!
            valid_lo = [True] * 64
            sc_lo = [sc_hi] * 64

            for fi in f_lo_idx:
                bh = bf[fi] | f_hi[fi][hi]
                lo_t = f_lo[fi]
                for lo in range(64):
                    if valid_lo[lo]:
                        fm = bh | lo_t[lo]
                        if fm == 4095:
                            valid_lo[lo] = False
                        else:
                            sc_lo[lo] += q3m[fm]

            for pi in p_lo_idx:
                bh1 = bp1[pi] | p1_hi[pi][hi]
                bh2 = bp2[pi] | p2_hi[pi][hi]
                lo1 = p1_lo[pi]
                lo2 = p2_lo[pi]
                for lo in range(64):
                    if valid_lo[lo]:
                        i1 = m3i[bh1 | lo1[lo]]
                        if i1 != N_F:
                            i2 = m3i[bh2 | lo2[lo]]
                            if i2 != N_F:
                                sc_lo[lo] += W23[i1][i2]

            for gi in g_lo_idx:
                bh1 = bg1[gi] | g1_hi[gi][hi]
                bh2 = bg2[gi] | g2_hi[gi][hi]
                lo1 = g1_lo[gi]
                lo2 = g2_lo[gi]
                for lo in range(64):
                    if valid_lo[lo]:
                        sc_lo[lo] += Q02_tbl[bh1 | lo1[lo]][bh2 | lo2[lo]]

            for lo in range(64):
                if valid_lo[lo]:
                    c1_valid_cnt += 1
                    v = sc_lo[lo]
                    if v > c1_max:
                        c1_max = v

    assert c1_max == cert["case1_max_num"]
    overall = max(c1_max, c2b_max, c2a_max)
    assert overall == cert["exact_numerator_DEN4"]
    pi_frac = Fraction(overall, DEN4)
    c_frac = Fraction(1) - pi_frac
    assert f"{pi_frac.numerator}/{pi_frac.denominator}" == cert["exact_fraction_pi_e_Q3"]
    assert f"{c_frac.numerator}/{c_frac.denominator}" == cert["exact_fraction_c_Q3"]
    assert pi_frac < Fraction(21, 25) and c_frac > Fraction(4, 25)
    print(
        f"[4/6] PASS: Three-way Q_4 dichotomy verified exhaustively: "
        f"Case 1 ({c1_valid_cnt:,} valid Q_4s, max={c1_max:,}), Case 2b ({c2b_valid_cnt:,} reps, max={c2b_max:,}), "
        f"Case 2a (max={c2a_max:,}) => pi_e(Q_3) <= {pi_frac} < 21/25, c(Q_3) >= {c_frac} > 4/25"
    )

    # [5] Exact finite-n residual maxima & 5 sharp crossovers
    d01_max = max(Q01[a][a] for a in range(2))
    d12_max = max(Q12[t][f][f] for t in (0, 1) for f in range(8))
    fn = cert["finite_n_raw"]
    assert d01_max == fn["d01_max"] and d12_max == fn["d12_max"]
    assert d23_max == fn["d23_max"] and d02_max == fn["d02_max"]

    C01 = Fraction(d01_max, S * S)
    C12 = Fraction(d12_max, S * S)
    C_nm3 = Fraction(d23_max, 16 * S * S) + Fraction(4 * d02_max, S * S)
    C02_dg = Fraction(2 * d02_max, S * S)

    def B3e(n: int) -> Fraction:
        return pi_frac + C01 * Fraction(1, n - 1) + C12 * Fraction(1, n - 2) + C_nm3 * Fraction(1, n - 3) + C02_dg * Fraction(1, (n - 2) * (n - 3))

    expected_cross = [
        ("Q_4 avg (29/32)", Fraction(29, 32), 37),
        ("Q_5 avg (9/10)", Fraction(9, 10), 40),
        ("Q_6 avg (85/96)", Fraction(85, 96), 52),
        ("Offner 2009 (217125/245760 = 14475/16384)", Fraction(217125, 245760), 54),
        ("21/25 (0.84)", Fraction(21, 25), 10826),
    ]
    for name, target, n0 in expected_cross:
        assert B3e(n0 - 1) >= target and B3e(n0) < target, f"Crossover mismatch for {name}"
    print("[5/6] PASS: All 4 finite-n residual maxima and all 5 sharp crossovers (37, 40, 52, 54, 10826) verified")

    # [6] Exact Q_4 (3-edge) and Q_5 (8-edge) hitting witnesses + AKS 4-coloring check on Q_3..Q_5
    for n, hit_key, exp_sz in ((4, "witness_q4_hit_3", 3), (5, "witness_q5_hit_8", 8)):
        hit = set((min(u, v), max(u, v)) for u, v in cert[hit_key])
        assert len(hit) == exp_sz
        for dirs in itertools.combinations(range(n), 3):
            rem = [d for d in range(n) if d not in dirs]
            for fb in range(1 << (n - 3)):
                base = sum((((fb >> k) & 1) << rem[k]) for k in range(n - 3))
                found = False
                for mask in range(8):
                    u = base | sum((((mask >> k) & 1) << dirs[k]) for k in range(3))
                    for k in range(3):
                        if not ((mask >> k) & 1):
                            v = u ^ (1 << dirs[k])
                            if ((u, v) if u < v else (v, u)) in hit:
                                found = True
                                break
                    if found:
                        break
                assert found, f"Witness {hit_key} missed a Q_3 in Q_{n}"

    # Verify AKS 4-coloring class (0, 1) exact size (n-2)*2^(n-3) and Q_3 hitting on Q_3, Q_4, Q_5
    for n in (3, 4, 5):
        hit_aks = set()
        for v in range(1 << n):
            for i in range(n):
                if (v >> i) & 1:
                    continue
                if (v.bit_count() % 2 == 0) and ((v & ((1 << i) - 1)).bit_count() % 2 == 1):
                    hit_aks.add((v, v ^ (1 << i)))
        assert len(hit_aks) == (n - 2) * (1 << (n - 3))
        for dirs in itertools.combinations(range(n), 3):
            rem = [d for d in range(n) if d not in dirs]
            for fb in range(1 << (n - 3)):
                base = sum((((fb >> k) & 1) << rem[k]) for k in range(n - 3))
                found = False
                for mask in range(8):
                    u = base | sum((((mask >> k) & 1) << dirs[k]) for k in range(3))
                    for k in range(3):
                        if not ((mask >> k) & 1):
                            if (u, u ^ (1 << dirs[k])) in hit_aks:
                                found = True
                                break
                    if found:
                        break
                assert found

    elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    print(f"[6/6] PASS: Exact Q_4 (3-edge), Q_5 (8-edge) witnesses & AKS coloring verified ({elapsed_ms} ms total)")


if __name__ == "__main__":
    main()
