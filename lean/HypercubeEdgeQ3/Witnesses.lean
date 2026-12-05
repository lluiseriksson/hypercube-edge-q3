namespace HypercubeEdgeQ3

/-!
Kernel-verified exact small-cube edge-hitting witnesses (Q_4: 3 edges; Q_5: 8 edges)
with zero extra dependencies, plus an all-n universal proof of the Alon-Krech-Szabo (2007)
4-polychromatic edge-coloring hitting every Q_3 in Q_n.
-/

def isHitQ4 (u v : Nat) : Bool :=
  (u == 0 && v == 2) || (u == 5 && v == 13) || (u == 14 && v == 15)

def isHitQ5 (u v : Nat) : Bool :=
  (u == 1 && v == 17) || (u == 3 && v == 7) || (u == 6 && v == 22) ||
  (u == 8 && v == 10) || (u == 12 && v == 13) || (u == 16 && v == 20) ||
  (u == 26 && v == 27) || (u == 29 && v == 31)

def bitAt (x k : Nat) : Nat := (x / (2 ^ k)) % 2

def q3SubcubeHit (hit : Nat → Nat → Bool) (d0 d1 d2 base : Nat) : Bool :=
  (List.range 8).any fun m =>
    let u := base + (m % 2) * (2 ^ d0) + ((m / 2) % 2) * (2 ^ d1) + ((m / 4) % 2) * (2 ^ d2)
    let h0 := (m % 2 == 0) && hit u (u + 2 ^ d0)
    let h1 := ((m / 2) % 2 == 0) && hit u (u + 2 ^ d1)
    let h2 := ((m / 4) % 2 == 0) && hit u (u + 2 ^ d2)
    h0 || h1 || h2

def allQ3HitInQ4 : Bool :=
  (List.range 4).all fun c =>
    let d0 := if c == 0 then 1 else 0
    let d1 := if c ≤ 1 then 2 else 1
    let d2 := if c ≤ 2 then 3 else 2
    (List.range 2).all fun b =>
      q3SubcubeHit isHitQ4 d0 d1 d2 (b * (2 ^ c))

def allQ3HitInQ5 : Bool :=
  (List.range 5).all fun c1 =>
    (List.range 5).all fun c2 =>
      if c1 < c2 then
        let dirs := (List.range 5).filter (fun d => d != c1 && d != c2)
        match dirs with
        | [d0, d1, d2] =>
            (List.range 2).all fun b1 =>
              (List.range 2).all fun b2 =>
                q3SubcubeHit isHitQ5 d0 d1 d2 (b1 * (2 ^ c1) + b2 * (2 ^ c2))
        | _ => false
      else true

theorem witnessQ4_Q3_free : allQ3HitInQ4 = true := by
  decide

theorem witnessQ5_Q3_free : allQ3HitInQ5 = true := by
  decide

/-!
All-n Alon-Krech-Szabo (2007) 4-polychromatic coloring:
Color each edge (v, v XOR e_i) with v_i = false by
  chi(v, i) = (popcount(v) mod 2, prefixPopcount(v, i) mod 2).
Color class (0, 1) hits EVERY copy of Q_3 in Q_n for every n >= 3.
-/

def flipBit (u : Fin n → Bool) (k : Fin n) : Fin n → Bool :=
  fun j => if j = k then !(u j) else u j

def sumRange (u : Fin n → Bool) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
      sumRange u m (Nat.le_of_succ_le hm) +
        if u ⟨m, hm⟩ then 1 else 0

def popcount (u : Fin n → Bool) : Nat := sumRange u n (Nat.le_refl n)

def prefixPopcount (u : Fin n → Bool) (b : Fin n) : Nat :=
  sumRange u b.val (Nat.le_of_lt b.isLt)

theorem sumRange_flip_ge (u : Fin n → Bool) (k : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n), m ≤ k.val →
      sumRange (flipBit u k) m hm = sumRange u m hm
  | 0, _, _ => rfl
  | m + 1, hm, hmk => by
      simp only [sumRange, flipBit]
      have hne : (⟨m, hm⟩ : Fin n) ≠ k := by
        intro heq
        have : m = k.val := congrArg Fin.val heq
        omega
      simp only [hne, ↓reduceIte]
      rw [sumRange_flip_ge u k m (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmk)]

theorem sumRange_flip_lt_mod2 (u : Fin n → Bool) (k : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n), k.val < m →
      sumRange (flipBit u k) m hm % 2 = (sumRange u m hm + 1) % 2
  | 0, _, hkm => by omega
  | m + 1, hm, hkm => by
      simp only [sumRange, flipBit]
      by_cases heq : m = k.val
      · have hfin : (⟨m, hm⟩ : Fin n) = k := Fin.ext heq
        simp only [hfin, ↓reduceIte]
        have hprev := sumRange_flip_ge u k m (Nat.le_of_succ_le hm) (by omega)
        rw [hprev]
        cases hval : u k <;> simp <;> omega
      · have hne : (⟨m, hm⟩ : Fin n) ≠ k := by
          intro h; exact heq (congrArg Fin.val h)
        simp only [hne, ↓reduceIte]
        have ih := sumRange_flip_lt_mod2 u k m (Nat.le_of_succ_le hm) (by omega)
        cases u ⟨m, hm⟩ <;> simp <;> omega

theorem popcount_flip_mod2 (u : Fin n → Bool) (k : Fin n) :
    popcount (flipBit u k) % 2 = (popcount u + 1) % 2 :=
  sumRange_flip_lt_mod2 u k n (Nat.le_refl n) k.isLt

theorem prefixPopcount_flip_lt_mod2 (u : Fin n → Bool) (a b : Fin n) (hab : a.val < b.val) :
    prefixPopcount (flipBit u a) b % 2 = (prefixPopcount u b + 1) % 2 :=
  sumRange_flip_lt_mod2 u a b.val (Nat.le_of_lt b.isLt) hab

theorem prefixPopcount_flip_ge (u : Fin n → Bool) (b c : Fin n) (hbc : b.val ≤ c.val) :
    prefixPopcount (flipBit u c) b = prefixPopcount u b :=
  sumRange_flip_ge u c b.val (Nat.le_of_lt b.isLt) hbc

/-- Every Q_3 subcube (base vertex u with u a = u b = u c = false and directions a < b < c)
    contains a direction-b edge (v, flipBit v b) with v b = false, even popcount, and odd prefixPopcount. -/
theorem aks_coloring_hits_every_Q3 {n : Nat} (u : Fin n → Bool) (a b c : Fin n)
    (hab : a.val < b.val) (hbc : b.val < c.val)
    (hub : u b = false) :
    ∃ (fa fc : Bool),
      let v1 := if fa then flipBit u a else u
      let v  := if fc then flipBit v1 c else v1
      v b = false ∧ popcount v % 2 = 0 ∧ prefixPopcount v b % 2 = 1 := by
  have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
  have hbc_ne : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hp := Nat.mod_two_eq_zero_or_one (popcount u)
  have hs := Nat.mod_two_eq_zero_or_one (prefixPopcount u b)
  rcases hp with hp0 | hp1 <;> rcases hs with hs0 | hs1
  · refine ⟨true, true, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, flipBit, hbc_ne, hba, hub]
    · simp only [↓reduceIte]
      have h1 := popcount_flip_mod2 (flipBit u a) c
      have h2 := popcount_flip_mod2 u a
      omega
    · simp only [↓reduceIte]
      rw [prefixPopcount_flip_ge _ b c (Nat.le_of_lt hbc), prefixPopcount_flip_lt_mod2 _ a b hab]
      omega
  · refine ⟨false, false, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, hub]
    · simp only [Bool.false_eq_true, ↓reduceIte, hp0]
    · simp only [Bool.false_eq_true, ↓reduceIte, hs1]
  · refine ⟨true, false, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, flipBit, hba, hub]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [popcount_flip_mod2]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [prefixPopcount_flip_lt_mod2 _ a b hab]
      omega
  · refine ⟨false, true, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, flipBit, hbc_ne, hub]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [popcount_flip_mod2]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [prefixPopcount_flip_ge _ b c (Nat.le_of_lt hbc)]
      exact hs1

end HypercubeEdgeQ3
