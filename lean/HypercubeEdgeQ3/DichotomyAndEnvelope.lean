namespace HypercubeEdgeQ3

/-!
Exact three-way Q_4 active-support dichotomy exhaustiveness and
all-n non-asymptotic finite-n envelope domination theorems for B_3^e(n).
-/

def HasAdjPair (act : Fin 4 → Bool → Bool) : Prop :=
  ∃ (c1 c2 : Fin 4) (b1 b2 : Bool), c1 ≠ c2 ∧ act c1 b1 = true ∧ act c2 b2 = true

def HasOppPairOnly (act : Fin 4 → Bool → Bool) : Prop :=
  ¬ HasAdjPair act ∧ ∃ (c : Fin 4), act c false = true ∧ act c true = true

def AtMostOneActive (act : Fin 4 → Bool → Bool) : Prop :=
  ∀ (c1 c2 : Fin 4) (b1 b2 : Bool),
    act c1 b1 = true → act c2 b2 = true → c1 = c2 ∧ b1 = b2

theorem three_way_Q4_dichotomy (act : Fin 4 → Bool → Bool) :
    HasAdjPair act ∨ HasOppPairOnly act ∨ AtMostOneActive act := by
  by_cases hadj : HasAdjPair act
  · exact Or.inl hadj
  · by_cases hopp : ∃ (c : Fin 4), act c false = true ∧ act c true = true
    · exact Or.inr (Or.inl ⟨hadj, hopp⟩)
    · right; right
      intro c1 c2 b1 b2 h1 h2
      have hc : c1 = c2 := by
        apply Classical.byContradiction
        intro hne
        exact hadj ⟨c1, c2, b1, b2, hne, h1, h2⟩
      subst hc
      have hb : b1 = b2 := by
        cases b1 <;> cases b2
        · rfl
        · exact False.elim (hopp ⟨c1, h1, h2⟩)
        · exact False.elim (hopp ⟨c1, h2, h1⟩)
        · rfl
      exact ⟨rfl, hb⟩

def envNum (n : Int) : Int :=
  214987249 * (n - 1) * (n - 2) * (n - 3) +
  1600 * (n - 2) * (n - 3) +
  303252256 * (n - 1) * (n - 3) +
  267664656 * (n - 1) * (n - 2) +
  18291008 * (n - 1)

def targetNum (P n : Int) : Int :=
  P * 256000000 * (n - 1) * (n - 2) * (n - 3)

def shiftedCubic (c3 c2 c1 c0 m : Int) : Int :=
  c3 * m * m * m + c2 * m * m + c1 * m + c0

theorem shiftedCubic_pos {c3 c2 c1 c0 m : Int}
    (h3 : 0 < c3) (h2 : 0 < c2) (h1 : 0 < c1) (h0 : 0 < c0) (hm : 0 ≤ m) :
    0 < shiftedCubic c3 c2 c1 c0 m := by
  unfold shiftedCubic
  have hm2 : 0 ≤ m * m := Int.mul_nonneg hm hm
  have hm3 : 0 ≤ m * m * m := Int.mul_nonneg hm2 hm
  have t3 : 0 ≤ c3 * m * m * m := by
    have : c3 * m * m * m = c3 * (m * m * m) := by simp only [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (Int.le_of_lt h3) hm3
  have t2 : 0 ≤ c2 * m * m := by
    have : c2 * m * m = c2 * (m * m) := by simp only [Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (Int.le_of_lt h2) hm2
  have t1 : 0 ≤ c1 * m := Int.mul_nonneg (Int.le_of_lt h1) hm
  omega

def coeffA3 (P Q : Int) : Int := P * 256000000 - Q * 214987249
def coeffA2 (P Q : Int) : Int := -6 * coeffA3 P Q - Q * (1600 + 303252256 + 267664656)
def coeffA1 (P Q : Int) : Int := 11 * coeffA3 P Q + Q * (5 * 1600 + 4 * 303252256 + 3 * 267664656 - 18291008)
def coeffA0 (P Q : Int) : Int := -6 * coeffA3 P Q - Q * (6 * 1600 + 3 * 303252256 + 2 * 267664656 - 18291008)

def shiftC3 (P Q : Int) : Int := coeffA3 P Q
def shiftC2 (P Q n0 : Int) : Int := 3 * coeffA3 P Q * n0 + coeffA2 P Q
def shiftC1 (P Q n0 : Int) : Int := 3 * coeffA3 P Q * n0 * n0 + 2 * coeffA2 P Q * n0 + coeffA1 P Q
def shiftC0 (P Q n0 : Int) : Int :=
  coeffA3 P Q * n0 * n0 * n0 + coeffA2 P Q * n0 * n0 + coeffA1 P Q * n0 + coeffA0 P Q

private theorem diff_expand (P Q n0 m : Int) :
    targetNum P (n0 + m) - Q * envNum (n0 + m) =
      shiftedCubic (shiftC3 P Q) (shiftC2 P Q n0) (shiftC1 P Q n0) (shiftC0 P Q n0) m := by
  let n : Int := n0 + m
  change targetNum P n - Q * envNum n = _
  have hcub : (n - 1) * (n - 2) * (n - 3) = n * n * n - 6 * (n * n) + 11 * n - 6 := by
    have h1 : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [h1, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h2 : n * n * 3 = 3 * (n * n) := Int.mul_comm _ _
    have h3 : 3 * n * n = 3 * (n * n) := Int.mul_assoc 3 n n
    have h4 : 3 * n * 3 = 9 * n := by
      calc 3 * n * 3 = 3 * (3 * n) := Int.mul_comm _ _
        _ = (3 * 3) * n := (Int.mul_assoc 3 3 n).symm
        _ = 9 * n := rfl
    omega
  have h23 : (n - 2) * (n - 3) = n * n - 5 * n + 6 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h13 : (n - 1) * (n - 3) = n * n - 4 * n + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h12 : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hstd : targetNum P n - Q * envNum n =
      coeffA3 P Q * (n * n * n) + coeffA2 P Q * (n * n) + coeffA1 P Q * n + coeffA0 P Q := by
    unfold targetNum envNum coeffA2 coeffA1 coeffA0
    unfold coeffA3
    have htn : P * 256000000 * (n - 1) * (n - 2) * (n - 3) =
        (P * 256000000) * ((n - 1) * (n - 2) * (n - 3)) := by simp only [Int.mul_assoc]
    have he1 : 214987249 * (n - 1) * (n - 2) * (n - 3) =
        214987249 * ((n - 1) * (n - 2) * (n - 3)) := by simp only [Int.mul_assoc]
    have he2 : 1600 * (n - 2) * (n - 3) = 1600 * ((n - 2) * (n - 3)) := by simp only [Int.mul_assoc]
    have he3 : 303252256 * (n - 1) * (n - 3) = 303252256 * ((n - 1) * (n - 3)) := by simp only [Int.mul_assoc]
    have he4 : 267664656 * (n - 1) * (n - 2) = 267664656 * ((n - 1) * (n - 2)) := by simp only [Int.mul_assoc]
    rw [htn, he1, he2, he3, he4, hcub, h23, h13, h12]
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm]
    omega
  rw [hstd]
  unfold shiftedCubic shiftC3 shiftC2 shiftC1 shiftC0
  have hn2 : n * n = n0 * n0 + 2 * (n0 * m) + m * m := by
    change (n0 + m) * (n0 + m) = _
    simp only [Int.add_mul, Int.mul_add]
    have hcm : m * n0 = n0 * m := Int.mul_comm m n0
    omega
  have hn3 : n * n * n = n0 * n0 * n0 + 3 * (n0 * n0 * m) + 3 * (n0 * m * m) + m * m * m := by
    rw [hn2]
    change (n0 * n0 + 2 * (n0 * m) + m * m) * (n0 + m) = _
    simp only [Int.add_mul, Int.mul_add]
    have c1 : m * m * n0 = n0 * m * m := by rw [Int.mul_comm (m * m) n0, Int.mul_assoc]
    have c2 : 2 * (n0 * m) * n0 = 2 * (n0 * n0 * m) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have c3 : 2 * (n0 * m) * m = 2 * (n0 * m * m) := by simp only [Int.mul_assoc]
    omega
  rw [hn3, hn2]
  change _ = _
  simp only [n, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm]
  omega

private theorem dominate_of_shift (P Q n0 n : Int) (hn : n0 ≤ n)
    (h3 : 0 < shiftC3 P Q) (h2 : 0 < shiftC2 P Q n0)
    (h1 : 0 < shiftC1 P Q n0) (h0 : 0 < shiftC0 P Q n0) :
    Q * envNum n < targetNum P n := by
  have hm : 0 ≤ n - n0 := by omega
  have hdiff := diff_expand P Q n0 (n - n0)
  have heq : n0 + (n - n0) = n := by omega
  rw [heq] at hdiff
  have hpos := shiftedCubic_pos h3 h2 h1 h0 hm
  omega

-- 1. Beats Q_4 averaging (29/32) for all n >= 37 (sharp at n = 36)
theorem envelope_dominates_q4_all_n (n : Int) (hn : 37 ≤ n) :
    32 * envNum n < targetNum 29 n :=
  dominate_of_shift 29 32 37 n hn (by decide) (by decide) (by decide) (by decide)

theorem envelope_q4_sharp_36 : targetNum 29 36 ≤ 32 * envNum 36 := by decide

-- 2. Beats Q_5 averaging (9/10) for all n >= 40 (sharp at n = 39)
theorem envelope_dominates_q5_all_n (n : Int) (hn : 40 ≤ n) :
    10 * envNum n < targetNum 9 n :=
  dominate_of_shift 9 10 40 n hn (by decide) (by decide) (by decide) (by decide)

theorem envelope_q5_sharp_39 : targetNum 9 39 ≤ 10 * envNum 39 := by decide

-- 3. Beats Q_6 averaging (85/96) for all n >= 52 (sharp at n = 51)
theorem envelope_dominates_q6_all_n (n : Int) (hn : 52 ≤ n) :
    96 * envNum n < targetNum 85 n :=
  dominate_of_shift 85 96 52 n hn (by decide) (by decide) (by decide) (by decide)

theorem envelope_q6_sharp_51 : targetNum 85 51 ≤ 96 * envNum 51 := by decide

-- 4. Beats Offner's 2009 asymptotic bound (217125/245760 = 14475/16384) for all n >= 54 (sharp at n = 53)
theorem envelope_dominates_offner_all_n (n : Int) (hn : 54 ≤ n) :
    245760 * envNum n < targetNum 217125 n :=
  dominate_of_shift 217125 245760 54 n hn (by decide) (by decide) (by decide) (by decide)

theorem envelope_offner_sharp_53 : targetNum 217125 53 ≤ 245760 * envNum 53 := by decide

-- 5. Beats 21/25 = 0.84 for all n >= 10,826 (sharp at n = 10,825)
theorem envelope_dominates_21_25_all_n (n : Int) (hn : 10826 ≤ n) :
    25 * envNum n < targetNum 21 n :=
  dominate_of_shift 21 25 10826 n hn (by decide) (by decide) (by decide) (by decide)

theorem envelope_21_25_sharp_10825 : targetNum 21 10825 ≤ 25 * envNum 10825 := by decide

end HypercubeEdgeQ3
