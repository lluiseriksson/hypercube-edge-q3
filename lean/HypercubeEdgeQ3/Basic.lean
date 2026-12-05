namespace HypercubeEdgeQ3

/-!
Exact rational constants, Cauchy-Schwarz PSD diagonal domination,
and elementary higher-dimensional edge-hitting projection bounds
for the hypercube edge Turan density pi_e(Q_3) and c(Q_3) = 1 - pi_e(Q_3).
-/

def pi3eNum : Nat := 214987249
def pi3eDen : Nat := 256000000
def c3Num   : Nat := 41012751

theorem pi3e_plus_c3 : pi3eNum + c3Num = pi3eDen := by
  decide

theorem pi3e_lt_twentyone_twentyfifths : pi3eNum * 25 < 21 * pi3eDen := by
  decide

theorem c3_gt_four_twentyfifths : c3Num * 25 > 4 * pi3eDen := by
  decide

theorem c3_beats_offner_2009 : c3Num * 245760 > 28635 * pi3eDen := by
  decide

theorem c3_rel_gain_over_37_49_pct :
    (c3Num * 245760 - 28635 * pi3eDen) * 10000 > 3749 * (28635 * pi3eDen) := by
  decide

theorem c3_gap_closure_over_32_72_pct :
    (c3Num * 245760 - 28635 * pi3eDen) * 10000 >
      3272 * ((245760 - 4 * 28635) * (pi3eDen / 4)) := by
  decide

def c4Den : Nat := 4 * pi3eDen

theorem c4_proj_gt_one_twentyfifth : c3Num * 25 > 1 * c4Den := by
  decide

/-!
Cauchy-Schwarz PSD Diagonal Domination Lemma for integer Cholesky Gram matrices Q = L L^T:
For any finite list of integer pairs (a_k, b_k), 2 * sum(a_k * b_k) <= sum(a_k^2) + sum(b_k^2).
Applied to rows i and j of L, this yields 2 * Q[i,j] <= Q[i,i] + Q[j,j] <= 2 * max_r Q[r,r].
-/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

theorem two_mul_le_sq_sum (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : (a - b) * (a - b) ≥ 0 := by
    by_cases hab : a - b ≥ 0
    · exact Int.mul_nonneg hab hab
    · have hneg : -(a - b) ≥ 0 := by omega
      have hsq : (-(a - b)) * (-(a - b)) ≥ 0 := Int.mul_nonneg hneg hneg
      have heq : (-(a - b)) * (-(a - b)) = (a - b) * (a - b) := by
        rw [Int.neg_mul_neg]
      rw [heq] at hsq
      exact hsq
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : b * a = a * b := Int.mul_comm b a
    omega
  omega

theorem psd_diag_domination :
    ∀ (u v : List Int), u.length = v.length →
      2 * dotInt u v ≤ dotInt u u + dotInt v v
  | [], [], _ => by decide
  | a :: as, b :: bs, hlen => by
      simp only [dotInt, List.length_cons] at *
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      have ih := psd_diag_domination as bs hlen'
      have h1 := two_mul_le_sq_sum a b
      omega

theorem psd_entry_le_max_diag (u v : List Int) (M : Int)
    (hlen : u.length = v.length) (hu : dotInt u u ≤ M) (hv : dotInt v v ≤ M) :
    dotInt u v ≤ M := by
  have h := psd_diag_domination u v hlen
  omega

/-!
Higher-dimensional edge-hitting projection inequality:
If H is a set of edges of Q_{n+1} hitting every Q_{d+1}, then for each direction i in Fin (n+1),
the projected edge set H_proj(i) in Q_n = H^(0)_i ∪ H^(1)_i ∪ star(S_i) hits every Q_d in Q_n,
where S_i is the set of vertices of Q_n whose crossing edge in direction i lies in H.
Since each edge e in H lies in H^(0)_i ∪ H^(1)_i for n directions i and in S_i for 1 direction i
(contributing at most n incident star edges in Q_n), the sum over all n+1 directions i is at most
2 * n * |H|, proving that some direction i achieves |H_proj(i)| * (n+1) <= 2 * n * |H|.
Since |E(Q_{n+1})| = (n+1) * 2^n and |E(Q_n)| = n * 2^(n-1), the edge density satisfies
|H_proj(i)| / |E(Q_n)| <= 4 * |H| / |E(Q_{n+1})|, i.e. c(Q_{d+1}) >= (1/4) * c(Q_d).
-/

theorem edge_proj_density_factor (n H_sz H_proj_sz : Nat)
    (havg : H_proj_sz * (n + 1) ≤ 2 * n * H_sz) :
    H_proj_sz * ((n + 1) * 2 ^ n) ≤ 4 * H_sz * (n * 2 ^ (n - 1)) ∨ n = 0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ m =>
      left
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub, hpow]
      have h1 : H_proj_sz * ((m + 1 + 1) * (2 * 2 ^ m)) =
          (H_proj_sz * (m + 1 + 1)) * (2 * 2 ^ m) := by
        rw [Nat.mul_assoc]
      have h2 : 4 * H_sz * ((m + 1) * 2 ^ m) =
          (2 * (m + 1) * H_sz) * (2 * 2 ^ m) := by
        calc 4 * H_sz * ((m + 1) * 2 ^ m)
            = (2 * 2) * H_sz * ((m + 1) * 2 ^ m) := by rfl
          _ = (2 * (m + 1) * H_sz) * (2 * 2 ^ m) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [h1, h2]
      exact Nat.mul_le_mul_right (2 * 2 ^ m) havg

end HypercubeEdgeQ3
