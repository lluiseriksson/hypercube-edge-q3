import numpy as np, itertools, time, json, os, math
from fractions import Fraction
import cvxpy as cp

t0 = time.time()
edges4 = [(u, u ^ (1 << d)) for u in range(16) for d in range(4) if u < (u ^ (1 << d))]
e4_idx = {e: i for i, e in enumerate(edges4)}
edges3 = [(u, u ^ (1 << d)) for u in range(8) for d in range(3) if u < (u ^ (1 << d))]
e3_idx = {e: i for i, e in enumerate(edges3)}

perms3 = []
for p in itertools.permutations(range(3)):
    for flip in range(8):
        ep = [e3_idx[(min(sum((((u>>p[i])&1)<<i) for i in range(3))^flip, sum((((v>>p[i])&1)<<i) for i in range(3))^flip),
                      max(sum((((u>>p[i])&1)<<i) for i in range(3))^flip, sum((((v>>p[i])&1)<<i) for i in range(3))^flip))] for u,v in edges3]
        perms3.append(ep)

mask_to_orb = np.full(4096, -1, dtype=np.int32)
orbits = []
for m in range(4095):
    if mask_to_orb[m] != -1: continue
    oid = len(orbits); orb = set()
    for ep in perms3:
        nm = sum((((m >> i) & 1) << ep[i]) for i in range(12))
        orb.add(nm)
    for x in orb: mask_to_orb[x] = oid
    orbits.append((min(orb), len(orb), bin(m).count('1')))
nO = len(orbits)
dens3 = np.array([o[2] / 12.0 for o in orbits])

e_f1 = [e3_idx[(0,1)], e3_idx[(2,3)], e3_idx[(0,2)], e3_idx[(1,3)]]
e_f2 = [e3_idx[(0,1)], e3_idx[(4,5)], e3_idx[(0,4)], e3_idx[(1,5)]]
M12_int = [np.zeros((nO, 8, 8), dtype=np.int64) for _ in range(2)]
M01_int = np.zeros((nO, 2, 2), dtype=np.int64)
for oid, (rep, sz, _) in enumerate(orbits):
    for ep in perms3:
        nm = sum((((rep >> i) & 1) << ep[i]) for i in range(12))
        t = (nm >> e_f1[0]) & 1
        f1 = (((nm >> e_f1[1]) & 1) | (((nm >> e_f1[2]) & 1) << 1) | (((nm >> e_f1[3]) & 1) << 2))
        f2 = (((nm >> e_f2[1]) & 1) | (((nm >> e_f2[2]) & 1) << 1) | (((nm >> e_f2[3]) & 1) << 2))
        M12_int[t][oid, f1, f2] += 1
        M01_int[oid, (nm >> e3_idx[(0,1)]) & 1, (nm >> e3_idx[(0,2)]) & 1] += 1
M12 = [M12_int[t] / 48.0 for t in range(2)]
M01 = M01_int / 48.0

facets_e = []
for c in range(4):
    rem = [d for d in range(4) if d != c]
    for b in range(2):
        facets_e.append([e4_idx[(min((b<<c)|sum((((u3>>i)&1)<<rem[i]) for i in range(3)), (b<<c)|sum((((v3>>i)&1)<<rem[i]) for i in range(3))),
                                 max((b<<c)|sum((((u3>>i)&1)<<rem[i]) for i in range(3)), (b<<c)|sum((((v3>>i)&1)<<rem[i]) for i in range(3))))] for u3,v3 in edges3])

adj_pairs_e = []
for c1 in range(4):
    for c2 in range(c1 + 1, 4):
        rem2 = [d for d in range(4) if d not in (c1, c2)]
        for b1 in range(2):
            for b2 in range(2):
                fe1, fe2 = [], []
                for u3, v3 in edges3:
                    u4 = (b1<<c1) | (((u3&1)<<rem2[0]) | (((u3>>1)&1)<<rem2[1]) | ((((u3>>2)&1)^b2)<<c2))
                    v4 = (b1<<c1) | (((v3&1)<<rem2[0]) | (((v3>>1)&1)<<rem2[1]) | ((((v3>>2)&1)^b2)<<c2))
                    fe1.append(e4_idx[(min(u4,v4), max(u4,v4))])
                    u4b = (b2<<c2) | (((u3&1)<<rem2[0]) | (((u3>>1)&1)<<rem2[1]) | ((((u3>>2)&1)^b1)<<c1))
                    v4b = (b2<<c2) | (((v3&1)<<rem2[0]) | (((v3>>1)&1)<<rem2[1]) | ((((v3>>2)&1)^b1)<<c1))
                    fe2.append(e4_idx[(min(u4b,v4b), max(u4b,v4b))])
                adj_pairs_e.append((fe1, fe2))

# Unordered (0, 2) 10-flag pairs in Q_4 (48 unordered pairs of orthogonal Q_2s sharing vertex v)
q2_sym_map = np.zeros(16, dtype=np.int16)
q2_sym_reps = []
for m in range(16):
    e01, e23, e02, e13 = (m>>0)&1, (m>>1)&1, (m>>2)&1, (m>>3)&1
    sw = e02 | (e13 << 1) | (e01 << 2) | (e23 << 3)
    rep = min(m, sw)
    if rep not in q2_sym_reps: q2_sym_reps.append(rep)
    q2_sym_map[m] = q2_sym_reps.index(rep)

pairs_02 = []
for v in range(16):
    for (a,b), (c,d) in [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]:
        def q2e(v0, x, y):
            v1 = v0 ^ (1<<x); v2 = v0 ^ (1<<y); v3 = v1 ^ (1<<y)
            return [e4_idx[(min(v0,v1),max(v0,v1))], e4_idx[(min(v2,v3),max(v2,v3))],
                    e4_idx[(min(v0,v2),max(v0,v2))], e4_idx[(min(v1,v3),max(v1,v3))]]
        pairs_02.append((q2e(v,a,b), q2e(v,c,d)))

f2_edges = [e3_idx[(0,1)], e3_idx[(2,3)], e3_idx[(0,2)], e3_idx[(1,3)]]
perms2_v = [[(((v & 1) << 1) | ((v >> 1) & 1) if swap else v) ^ fl for v in range(4)] for swap in [False, True] for fl in range(4)]
q2_e_list = [(0,1),(2,3),(0,2),(1,3)]
q2_e_idx = {e: i for i, e in enumerate(q2_e_list)}
q2_perms = [[q2_e_idx[(min(pv[u],pv[v]), max(pv[u],pv[v]))] for u,v in q2_e_list] for pv in perms2_v]
q3_ext_perms = [[e3_idx[(min(pv[u&3]|(u&4), pv[v&3]|(v&4)), max(pv[u&3]|(u&4), pv[v&3]|(v&4)))] for u,v in edges3] for pv in perms2_v]

q2_canon_t, q2_to_canon_p, q2_types = {}, {}, []
for m2 in range(16):
    best, bp = 99, 0
    for pi, ep in enumerate(q2_perms):
        nm = sum((((m2 >> j) & 1) << ep[j]) for j in range(4))
        if nm < best: best, bp = nm, pi
    q2_canon_t[m2] = best; q2_to_canon_p[m2] = bp
    if best not in q2_types: q2_types.append(best)

tight_order = [142, 132, 133, 139, 129, 44, 115, 111, 11, 113, 43, 105, 106, 95, 141, 70, 100, 134, 135, 96, 34, 0, 107]
A_list = sorted(tight_order[:18])
A = set(A_list)
inA = np.array([mask_to_orb[m] in A for m in range(4096)], dtype=bool)

type_flags, type_stabs, m3_canon_to_full = [], [], {}
for ti, t in enumerate(q2_types):
    stab = [pi for pi, ep in enumerate(q2_perms) if sum((((t >> j) & 1) << ep[j]) for j in range(4)) == t]
    type_stabs.append(stab)
    fl = [m for m in range(4095) if mask_to_orb[m] in A and sum((((m >> f2_edges[b]) & 1) << b) for b in range(4)) == t]
    type_flags.append(fl)
    for fi, m in enumerate(fl): m3_canon_to_full[m] = (ti, fi)

offsets = [0]
for fl in type_flags: offsets.append(offsets[-1] + len(fl))
N_F = offsets[-1]
bsizes = [len(fl) for fl in type_flags]

m3_full = np.full(4096, -1, dtype=np.int16)
for m in range(4095):
    if mask_to_orb[m] not in A: continue
    m2 = sum((((m >> f2_edges[b]) & 1) << b) for b in range(4))
    pi = q2_to_canon_p[m2]
    mc = sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))
    ti, fi = m3_canon_to_full[mc]
    m3_full[m] = offsets[ti] + fi

stab_flag_perms = []
for ti, (fl, stab) in enumerate(zip(type_flags, type_stabs)):
    f_to_i = {m: i for i, m in enumerate(fl)}
    stab_flag_perms.append([[f_to_i[sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))] for m in fl] for pi in stab])

fA, fB = facets_e[6], facets_e[4]
fixed_set = set(fA) | set(fB)
free_edges = [i for i in range(32) if i not in fixed_set]
canon_pairs = []
for ti, (fl, stab) in enumerate(zip(type_flags, type_stabs)):
    seen_p = set()
    for i, m1 in enumerate(fl):
        for j in range(i, len(fl)):
            m2 = fl[j]
            if (m1, m2) in seen_p: continue
            canon_pairs.append((m1, m2))
            for pi in stab:
                a1 = sum((((m1 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                a2 = sum((((m2 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                seen_p.add((a1, a2)); seen_p.add((a2, a1))
P = len(canon_pairs)

c_vals = np.arange(4096, dtype=np.uint32)
free_f = np.zeros((8, 4096), dtype=np.int16)
for fi_idx, fe in enumerate(facets_e):
    for b, ei in enumerate(fe):
        if ei in free_edges: free_f[fi_idx] |= (((c_vals >> free_edges.index(ei)) & 1) << b).astype(np.int16)
free_pf1 = np.zeros((24, 4096), dtype=np.int16)
free_pf2 = np.zeros((24, 4096), dtype=np.int16)
for pi_idx, (fe1, fe2) in enumerate(adj_pairs_e):
    for b, ei in enumerate(fe1):
        if ei in free_edges: free_pf1[pi_idx] |= (((c_vals >> free_edges.index(ei)) & 1) << b).astype(np.int16)
    for b, ei in enumerate(fe2):
        if ei in free_edges: free_pf2[pi_idx] |= (((c_vals >> free_edges.index(ei)) & 1) << b).astype(np.int16)
free_02_1 = np.zeros((48, 4096), dtype=np.int16)
free_02_2 = np.zeros((48, 4096), dtype=np.int16)
for pi_idx, (e1, e2) in enumerate(pairs_02):
    for b, ei in enumerate(e1):
        if ei in free_edges: free_02_1[pi_idx] |= (((c_vals >> free_edges.index(ei)) & 1) << b).astype(np.int16)
    for b, ei in enumerate(e2):
        if ei in free_edges: free_02_2[pi_idx] |= (((c_vals >> free_edges.index(ei)) & 1) << b).astype(np.int16)

base_f = np.zeros((P, 8), dtype=np.int16)
base_pf1 = np.zeros((P, 24), dtype=np.int16)
base_pf2 = np.zeros((P, 24), dtype=np.int16)
base_02_1 = np.zeros((P, 48), dtype=np.int16)
base_02_2 = np.zeros((P, 48), dtype=np.int16)
for p_idx, (m1, m2) in enumerate(canon_pairs):
    bm = 0
    for b in range(12):
        if (m1 >> b) & 1: bm |= (1 << fA[b])
        if (m2 >> b) & 1: bm |= (1 << fB[b])
    for fi_idx, fe in enumerate(facets_e):
        base_f[p_idx, fi_idx] = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe))
    for pi_idx, (fe1, fe2) in enumerate(adj_pairs_e):
        base_pf1[p_idx, pi_idx] = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe1))
        base_pf2[p_idx, pi_idx] = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe2))
    for pi_idx, (e1, e2) in enumerate(pairs_02):
        base_02_1[p_idx, pi_idx] = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e1))
        base_02_2[p_idx, pi_idx] = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e2))

# Build Case 2b profiles
f0, f1 = facets_e[0], facets_e[1]
cross_edges = [i for i in range(32) if i not in (set(f0) | set(f1))]
c256 = np.arange(256, dtype=np.uint32)
cross_side = np.zeros((6, 256), dtype=np.int16)
for si in range(6):
    for b, ei in enumerate(facets_e[si + 2]):
        if ei in cross_edges: cross_side[si] |= (((c256 >> cross_edges.index(ei)) & 1) << b).astype(np.int16)

A_masks = [m for m in range(4095) if mask_to_orb[m] in A]
opp_pairs = []
for o0 in A_list:
    m0 = orbits[o0][0]
    stab = [ep for ep in perms3 if sum((((m0 >> i) & 1) << ep[i]) for i in range(12)) == m0]
    seen_m1 = set()
    for m1 in A_masks:
        if mask_to_orb[m1] < o0 or m1 in seen_m1: continue
        opp_pairs.append((m0, m1))
        for ep in stab: seen_m1.add(sum((((m1 >> i) & 1) << ep[i]) for i in range(12)))

prof_set = set()
for m0, m1 in opp_pairs:
    bm = 0
    for b in range(12):
        if (m0 >> b) & 1: bm |= (1 << f0[b])
        if (m1 >> b) & 1: bm |= (1 << f1[b])
    valid = np.ones(256, dtype=bool)
    side_orbs = np.zeros((6, 256), dtype=np.int16)
    for si in range(6):
        bf = sum((((bm >> ei) & 1) << b) for b, ei in enumerate(facets_e[si + 2]))
        fm = bf | cross_side[si]
        valid &= (fm != 4095) & (~inA[fm])
        side_orbs[si] = mask_to_orb[np.minimum(fm, 4094)]
    o0, o1 = int(mask_to_orb[m0]), int(mask_to_orb[m1])
    for c in np.nonzero(valid)[0]:
        prof_set.add(tuple(sorted([o0, o1] + [int(side_orbs[si, c]) for si in range(6)])))
prof_2b = np.array(sorted(prof_set), dtype=np.int32)
print(f'Setup complete in {time.time()-t0:.2f}s (P={P}, C2b={len(prof_2b):,})', flush=True)

def symmetrize_W23(Z_vals):
    W = np.zeros((N_F, N_F))
    for bi, (Zv, sp) in enumerate(zip(Z_vals, stab_flag_perms)):
        avg = np.zeros_like(Zv)
        for perm in sp: avg += Zv[np.ix_(perm, perm)]
        avg /= len(sp)
        W[offsets[bi]:offsets[bi+1], offsets[bi]:offsets[bi+1]] = avg
    return W

def eval_c1(q3_sc, W23, W02, thresh):
    q3_sc_m = np.zeros(4096, dtype=np.float64)
    q3_sc_m[:4095] = q3_sc[mask_to_orb[:4095]]
    Wpad = np.zeros((N_F + 1, N_F + 1), dtype=np.float64)
    Wpad[:N_F, :N_F] = W23
    m3_idx = np.where(m3_full >= 0, m3_full, N_F)
    W02_16 = W02[q2_sym_map][:, q2_sym_map] / 48.0
    max_val = -1e9
    top_hits = []
    for p_idx in range(P):
        valid = np.ones(4096, dtype=bool)
        sc = np.zeros(4096, dtype=np.float64)
        for fi_idx in range(8):
            fm = base_f[p_idx, fi_idx] | free_f[fi_idx]
            if fi_idx not in (4, 6): valid &= (fm != 4095)
            sc += q3_sc_m[fm]
        sc *= 0.125
        for pi_idx in range(24):
            f1 = m3_idx[base_pf1[p_idx, pi_idx] | free_pf1[pi_idx]]
            f2 = m3_idx[base_pf2[p_idx, pi_idx] | free_pf2[pi_idx]]
            sc += Wpad[f1, f2] / 24.0
        for pi_idx in range(48):
            g1 = base_02_1[p_idx, pi_idx] | free_02_1[pi_idx]
            g2 = base_02_2[p_idx, pi_idx] | free_02_2[pi_idx]
            sc += W02_16[g1, g2]
        sc[~valid] = -1e9
        loc_max = float(sc.max())
        if loc_max > max_val: max_val = loc_max
        if loc_max > thresh:
            top_hits.append((loc_max, p_idx, int(np.argmax(sc))))
    top_hits.sort(reverse=True)
    return max_val, top_hits

def get_q4_feats(p_idx, c):
    orbs = [int(mask_to_orb[base_f[p_idx, fi] | free_f[fi, c]]) for fi in range(8)]
    b_mats = [np.zeros((b, b)) for b in bsizes]
    for pi_idx in range(24):
        i1 = int(m3_full[base_pf1[p_idx, pi_idx] | free_pf1[pi_idx, c]])
        i2 = int(m3_full[base_pf2[p_idx, pi_idx] | free_pf2[pi_idx, c]])
        if i1 >= 0 and i2 >= 0:
            for bi in range(6):
                if offsets[bi] <= i1 < offsets[bi+1]:
                    l1, l2 = i1 - offsets[bi], i2 - offsets[bi]
                    sp = stab_flag_perms[bi]
                    w = 1.0 / (24.0 * len(sp))
                    for perm in sp: b_mats[bi][perm[l1], perm[l2]] += w
                    break
    m02 = np.zeros((10, 10))
    for pi_idx in range(48):
        g1 = q2_sym_map[base_02_1[p_idx, pi_idx] | free_02_1[pi_idx, c]]
        g2 = q2_sym_map[base_02_2[p_idx, pi_idx] | free_02_2[pi_idx, c]]
        m02[g1, g2] += 1.0 / 96.0
        m02[g2, g1] += 1.0 / 96.0
    return orbs, [(bi, m) for bi, m in enumerate(b_mats) if m.any()], m02

rng = np.random.default_rng(29)
selected_c1 = set()
for p_idx in range(0, P, 3):
    for c in [0, 4095, 2047, 1365, 2730, int(rng.integers(4096))]:
        if all(((base_f[p_idx, fi] | free_f[fi, c]) != 4095) for fi in range(8)):
            selected_c1.add((p_idx, c))
sel_c1_list = list(selected_c1)
sel_c1_feats = [get_q4_feats(p, c) for p, c in sel_c1_list]
sel_c2b = set(range(0, len(prof_2b), 1200))

best_sol = None
for it in range(1, 18):
    lam = cp.Variable()
    lamA = cp.Variable()
    lamOut = cp.Variable()
    m02_max = cp.Variable()
    X0 = cp.Variable((8, 8), PSD=True)
    X1 = cp.Variable((8, 8), PSD=True)
    X01 = cp.Variable((2, 2), PSD=True)
    Z02 = cp.Variable((10, 10), PSD=True)
    Z_blocks = [cp.Variable((b, b), PSD=True) for b in bsizes]
    cons = []
    q3_expr = [dens3[o] + cp.sum(cp.multiply(X0, M12[0][o])) + cp.sum(cp.multiply(X1, M12[1][o])) + cp.sum(cp.multiply(X01, M01[o])) for o in range(nO)]
    for o in range(nO):
        cons.append(q3_expr[o] <= (lamA if o in A else lamOut))
    for i in range(10):
        cons.append(Z02[i, i] <= m02_max)
    cons.append(0.125 * lamA + 0.875 * lamOut + m02_max <= lam)
    cons.append(lamOut + m02_max <= lam)
    cons.append(sum(cp.trace(Z) for Z in Z_blocks) <= 45.0)
    for idx2b in sel_c2b:
        orbs = prof_2b[idx2b]
        cons.append(sum(q3_expr[int(o)] for o in orbs) / 8.0 + m02_max <= lam)
    for orbs, nz, m02 in sel_c1_feats:
        expr = sum(q3_expr[o] for o in orbs) / 8.0 + cp.sum(cp.multiply(Z02, m02))
        for bi, bm in nz:
            expr = expr + cp.sum(cp.multiply(Z_blocks[bi], bm))
        cons.append(expr <= lam)
    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.CLARABEL)
    q3_sc = np.array([dens3[o] + np.sum(X0.value * M12[0][o]) + np.sum(X1.value * M12[1][o]) + np.sum(X01.value * M01[o]) for o in range(nO)])
    W23 = symmetrize_W23([Z.value for Z in Z_blocks])
    W02 = Z02.value
    m02v = float(np.max(np.diag(W02)))
    maxA = max(q3_sc[o] for o in A)
    maxOut = max(q3_sc[o] for o in range(nO) if o not in A)
    c2a_val = max(0.125 * maxA + 0.875 * maxOut, maxOut) + m02v
    scores_2b = q3_sc[prof_2b].mean(axis=1) + m02v
    c2b_max = float(scores_2b.max())
    c1_max, hits = eval_c1(q3_sc, W23, W02, lam.value + 5e-5)
    true_ub = max(c1_max, c2b_max, c2a_val)
    print(f'Iter {it:2d} (|C1|={len(sel_c1_list):4d}, |C2b|={len(sel_c2b):3d}): sdp={lam.value:.6f}, m02={m02v:.4f}, C2a={c2a_val:.6f}, C2b={c2b_max:.6f}, C1={c1_max:.6f} => UB={true_ub:.6f} (c>={1-true_ub:.6f}) [{time.time()-t0:.1f}s]', flush=True)
    if best_sol is None or true_ub < best_sol[0]:
        best_sol = (true_ub, X0.value.copy(), X1.value.copy(), X01.value.copy(), W02.copy(), [Z.value.copy() for Z in Z_blocks])
    if true_ub <= lam.value + 2e-4:
        break
    bad_2b = np.argsort(-scores_2b)[:40]
    for idx2b in bad_2b:
        if scores_2b[idx2b] <= lam.value + 5e-5: break
        sel_c2b.add(int(idx2b))
    added = 0
    for val, p_idx, c in hits[:180]:
        if val <= lam.value + 5e-5: break
        if (p_idx, c) not in selected_c1:
            selected_c1.add((p_idx, c))
            sel_c1_list.append((p_idx, c))
            sel_c1_feats.append(get_q4_feats(p_idx, c))
            added += 1
    if added == 0 and c2b_max <= lam.value + 5e-5:
        break

# Exact integer Cholesky rounding & exact zero-float verification!
true_ub_f, X0v, X1v, X01v, W02v, Zv_list = best_sol
S = 4000
def int_chol(M, tol=1e-7):
    M = 0.5 * (M + M.T)
    vals, vecs = np.linalg.eigh(M)
    keep = vals > tol
    if not np.any(keep):
        return np.zeros((M.shape[0], 0), dtype=np.int64)
    L = vecs[:, keep] * np.sqrt(vals[keep])
    return np.rint(L * S).astype(np.int64)

L0 = int_chol(X0v)
L1 = int_chol(X1v)
L01 = int_chol(X01v)
L02 = int_chol(W02v)
L23_list = [int_chol(Z) for Z in Zv_list]

Q0 = L0 @ L0.T
Q1 = L1 @ L1.T
Q01 = L01 @ L01.T
Q02 = L02 @ L02.T

# Common denominator for Q_3: DEN3 = 48 * S^2
# dens3[o] = edges / 12 = (4 * edges * S^2) / (48 * S^2)
# M12[t] = M12_int / 48 => Q * M12_int / (48 * S^2)
# M01 = M01_int / 48 => Q01 * M01_int / (48 * S^2)
DEN3 = 48 * S * S
q3_int = np.zeros(nO, dtype=np.int64)
for o in range(nO):
    v = 4 * orbits[o][2] * S * S
    v += int(np.sum(Q0 * M12_int[0][o]))
    v += int(np.sum(Q1 * M12_int[1][o]))
    v += int(np.sum(Q01 * M01_int[o]))
    q3_int[o] = v

# Common denominator for Q_4: DEN4 = 8 * DEN3 = 384 * S^2!
# Wait: check each Q_4 term:
#  - Q_3 facet average: (sum of 8 q3_int) / (8 * 48 * S^2) = sum / (384 * S^2)! EXACT!
#  - (0,2) average over 48 unordered pairs: (sum of 48 Q02[g1,g2]) / (48 * S^2) = 8 * (sum of 48 Q02[g1,g2]) / (384 * S^2)! EXACT!
#  - (2,3) average over 24 adj pairs with Stab_{B_2}(t) averaging (|Stab(t)| divides 8):
#    (1/24) * (1/|Stab(t)|) * sum_{g in Stab(t)} Q_t[g(f1), g(f2)] / S^2
#    Since 384 / (24 * |Stab(t)|) = 16 / |Stab(t)| is an EXACT POSITIVE INTEGER (2, 4, or 8!!),
#    define Q23_sym_scaled[t] = (16 // |Stab(t)|) * sum_{g in Stab(t)} P_g Q_t P_g^T (ALL EXACT INTEGERS!)
#    Then (2,3) contribution = sum_{24 adj pairs} Q23_sym_scaled[f1, f2] / (384 * S^2)!!
DEN4 = 384 * S * S
W23_int = np.zeros((N_F + 1, N_F + 1), dtype=np.int64)
for bi, (Lb, sp) in enumerate(zip(L23_list, stab_flag_perms)):
    Qb = Lb @ Lb.T
    mult = 16 // len(sp)
    assert 16 % len(sp) == 0
    acc = np.zeros_like(Qb, dtype=np.int64)
    for perm in sp:
        acc += Qb[np.ix_(perm, perm)]
    W23_int[offsets[bi]:offsets[bi+1], offsets[bi]:offsets[bi+1]] = mult * acc

# Exact integer Case 2a & Case 2b!
# m02_int = max_i Q02[i, i], multiplied by 384 (Wait: in Q_4, (0,2) contributes 8 * (sum of 48 entries) / DEN4 <= 8 * 48 * max_diag / DEN4 = 384 * max_diag / DEN4!)
max_diag_02 = int(np.max(np.diag(Q02)))
maxA_int = int(max(q3_int[o] for o in A_list))
maxOut_int = int(max(q3_int[o] for o in range(nO) if o not in A))
c2a_int = max(maxA_int + 7 * maxOut_int, 8 * maxOut_int) + 384 * max_diag_02
c2b_int = int(np.max(np.sum(q3_int[prof_2b], axis=1))) + 384 * max_diag_02

# Exact integer Case 1 across ALL 991 * 4096 masks!
q3_m_int = np.zeros(4096, dtype=np.int64)
q3_m_int[:4095] = q3_int[mask_to_orb[:4095]]
m3_idx = np.where(m3_full >= 0, m3_full, N_F)
Q02_16 = (8 * Q02[q2_sym_map][:, q2_sym_map]).astype(np.int64)
c1_int = -10**18
for p_idx in range(P):
    valid = np.ones(4096, dtype=bool)
    sc = np.zeros(4096, dtype=np.int64)
    for fi_idx in range(8):
        fm = base_f[p_idx, fi_idx] | free_f[fi_idx]
        if fi_idx not in (4, 6): valid &= (fm != 4095)
        sc += q3_m_int[fm]
    for pi_idx in range(24):
        f1 = m3_idx[base_pf1[p_idx, pi_idx] | free_pf1[pi_idx]]
        f2 = m3_idx[base_pf2[p_idx, pi_idx] | free_pf2[pi_idx]]
        sc += W23_int[f1, f2]
    for pi_idx in range(48):
        g1 = base_02_1[p_idx, pi_idx] | free_02_1[pi_idx]
        g2 = base_02_2[p_idx, pi_idx] | free_02_2[pi_idx]
        sc += Q02_16[g1, g2]
    loc_max = int(sc[valid].max())
    if loc_max > c1_int: c1_int = loc_max

overall_int = max(c1_int, c2b_int, c2a_int)
pi_frac = Fraction(overall_int, DEN4)
c_frac = 1 - pi_frac
print('============================================================')
print(f'EXACT INTEGER DEN4 = {DEN4:,}')
print(f'Case 1  max = {c1_int:,} ({c1_int/DEN4:.10f})')
print(f'Case 2b max = {c2b_int:,} ({c2b_int/DEN4:.10f})')
print(f'Case 2a max = {c2a_int:,} ({c2a_int/DEN4:.10f})')
print(f'EXACT pi_e(Q_3) <= {pi_frac.numerator}/{pi_frac.denominator} = {float(pi_frac):.15f}')
print(f'EXACT c(Q_3)    >= {c_frac.numerator}/{c_frac.denominator} = {float(c_frac):.15f}')
print('============================================================')

cert = {
    'problem': 'hypercube_edge_turan_Q3',
    'scale_S': S,
    'DEN3': DEN3,
    'DEN4': DEN4,
    'active_q3_orbits': A_list,
    'active_q3_reps': [int(orbits[o][0]) for o in A_list],
    'q2_types': [int(t) for t in q2_types],
    'exact_numerator_DEN4': int(overall_int),
    'exact_fraction_pi_e_Q3': f'{pi_frac.numerator}/{pi_frac.denominator}',
    'exact_fraction_c_Q3': f'{c_frac.numerator}/{c_frac.denominator}',
    'case1_max_num': int(c1_int),
    'case2b_max_num': int(c2b_int),
    'case2a_max_num': int(c2a_int),
    'max_diag_Q02': int(max_diag_02),
    'L_01': L01.tolist(),
    'L_12': {'0': L0.tolist(), '1': L1.tolist()},
    'L_02': L02.tolist(),
    'L_23': {str(int(t)): L23_list[ti].tolist() for ti, t in enumerate(q2_types)},
    'finite_n_raw': {
        'd01_max': int(np.max(np.diag(Q01))),
        'd12_max': int(max(np.max(np.diag(Q0)), np.max(np.diag(Q1)))),
        'd23_max': int(np.max(np.diag(W23_int[:N_F, :N_F]))),
        'd02_max': int(max_diag_02),
    },
    'witness_q4_hit_3': [[0, 2], [5, 13], [14, 15]],
    'witness_q5_hit_8': [[1, 17], [3, 7], [6, 22], [8, 10], [12, 13], [16, 20], [26, 27], [29, 31]],
}
out_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'certs', 'cert_edge_q3.json')
with open(out_path, 'w', encoding='utf-8') as f:
    json.dump(cert, f, separators=(',', ':'))
print(f'Saved exact certificate to {out_path} ({os.path.getsize(out_path):,} bytes) in {time.time()-t0:.1f}s!')
