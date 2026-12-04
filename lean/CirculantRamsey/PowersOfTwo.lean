import CirculantRamsey.Lower

namespace CirculantRamsey
open Circulant

private theorem scaled_gap (a x y : Nat) : gap (a*x) (a*y) = a * gap x y := by
  simp [gap, Nat.mul_sub_left_distrib, Nat.mul_add]

/-- Three runs, in residue classes 0, b - 1, and 1 through b - 2. -/
private def runs (b r i : Nat) : Nat :=
  if i ≤ r then i*b
  else if i ≤ 2*r then (2*r+1-i)*b-1
  else 2*r+b-1-i

private theorem runs_bound (hb : 2 ≤ b) (hr : 1 ≤ r) (i : Nat) : runs b r i ≤ r*b := by
  unfold runs
  split
  · exact Nat.mul_le_mul_right _ (by omega)
  · split
    · have h := Nat.mul_le_mul_right b (show 2*r+1-i ≤ r by omega)
      omega
    · have h := Nat.mul_le_mul_right b hr
      simp only [Nat.one_mul] at h
      omega

private theorem runs_inj (hb : 2 ≤ b) (hr : 1 ≤ r) :
    Injective (fun i : Fin (2*r+b-1) => runs b r i.val) := by
  intro i j e
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have rem (t : Nat) (ht : 1 ≤ t) : (t*b-1)%b = b-1 := by
    have he : t*b-1 = (b-1) + (t-1)*b := by
      have hh : t*b = b + (t-1)*b := by
        conv => lhs; rw [show t = 1+(t-1) by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have mulinj {x y : Nat} (h : x*b = y*b) : x = y :=
    Nat.eq_of_mul_eq_mul_right (by omega) h
  have mulpos (t : Nat) (ht : 1 ≤ t) : b ≤ t*b := by
    simpa using Nat.mul_le_mul_right b ht
  change runs b r i.val = runs b r j.val at e
  unfold runs at e
  by_cases il : i.val ≤ r <;> by_cases jl : j.val ≤ r <;>
    by_cases im : i.val ≤ 2*r <;> by_cases jm : j.val ≤ 2*r <;>
    simp only [il, jl, im, jm, ite_true, ite_false] at e <;>
    try (exfalso; omega)
  all_goals first
    | exact mulinj e
    | (have h₃ := mulpos (2*r+1-i.val) (by omega)
       have h₄ := mulpos (2*r+1-j.val) (by omega)
       have h := mulinj (by omega : (2*r+1-i.val)*b = (2*r+1-j.val)*b)
       omega)
    | (have h := congrArg (· % b) e
       try simp only [Nat.mul_mod_left] at h
       try rw [rem (2*r+1-i.val) (by omega)] at h
       try rw [rem (2*r+1-j.val) (by omega)] at h
       repeat first | rw [Nat.mod_eq_of_lt (by omega)] at h
       omega)
private theorem runs_edges (hb : 2 ≤ b) (hr : 1 ≤ r) (i : Fin (2*r+b-1)) :
    gap (runs b r i.val) (runs b r (next i).val) = 1 ∨
    gap (runs b r i.val) (runs b r (next i).val) = b := by
  have hi := i.isLt
  have hn : (next i).val = if i.val+1 < 2*r+b-1 then i.val+1 else 0 := by
    change (i.val+1)%(2*r+b-1) = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.val+1 = 2*r+b-1 by omega, Nat.mod_self]
  rw [hn]
  by_cases h : i.val + 1 < 2*r+b-1
  · rw [ite_eq_left h]
    by_cases h₁ : i.val < r
    · right
      rw [runs, ite_eq_left (by omega), runs, ite_eq_left (by omega), Nat.add_mul, Nat.one_mul]
      unfold gap; omega
    · by_cases he : i.val = r
      · left
        rw [runs, ite_eq_left (by omega), runs, ite_eq_right (by omega), ite_eq_left (by omega),
          show 2*r+1-(i.val+1) = i.val by omega]
        have hp := Nat.mul_pos (show 0 < i.val by omega) (show 0 < b by omega)
        unfold gap; omega
      · by_cases h₂ : i.val < 2*r
        · right
          rw [runs, ite_eq_right (by omega), ite_eq_left (by omega), runs, ite_eq_right (by omega), ite_eq_left (by omega),
            show 2*r+1-i.val = (2*r+1-(i.val+1))+1 by omega, Nat.add_mul, Nat.one_mul]
          have hp := Nat.mul_pos (show 0 < 2*r+1-(i.val+1) by omega) (show 0 < b by omega)
          unfold gap; omega
        · left
          by_cases he₂ : i.val = 2*r
          · rw [runs, ite_eq_right (by omega), ite_eq_left (by omega), runs, ite_eq_right (by omega), ite_eq_right (by omega),
              show 2*r+1-i.val = 1 by omega, Nat.one_mul]
            unfold gap; omega
          · rw [runs, ite_eq_right (by omega), ite_eq_right (by omega), runs, ite_eq_right (by omega), ite_eq_right (by omega)]
            unfold gap; omega
  · rw [ite_eq_right h]
    simp only [runs, Nat.zero_le, ite_true, Nat.zero_mul]
    rw [ite_eq_right (by omega)]
    left
    by_cases he : b = 2
    · rw [ite_eq_left (by omega), show 2*r+1-i.val = 1 by omega, Nat.one_mul]
      unfold gap; omega
    · rw [ite_eq_right (by omega)]
      unfold gap; omega

/-- A simple cycle of length 2r + b - 1 on distances a and ab. -/
theorem twoDistances (a b r N : Nat) (ha : 0 < a) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hspan : a*(r*b) < N) (hd : 2*(a*b) ≤ N) :
    ∃ z : Cycle N (2*r+b-1), ∀ i,
      distance (z.vertex i) (z.vertex (next i)) = a ∨
      distance (z.vertex i) (z.vertex (next i)) = a*b := by
  have hab : a ≤ a*b := by simpa using Nat.mul_le_mul_left a (show 1 ≤ b by omega)
  refine ⟨ofNat (fun i => a*runs b r i.val) (fun i => ?_) (fun i j e => ?_), fun i => ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (runs_bound hb hr _)) hspan
  · exact runs_inj hb hr (Nat.eq_of_mul_eq_mul_left ha e)
  · rcases runs_edges hb hr i with h | h
    · left
      apply distance_of_gap _ _ _ (by omega)
      exact (scaled_gap ..).trans (by rw [h, Nat.mul_one])
    · right
      apply distance_of_gap _ _ _ hd
      exact (scaled_gap ..).trans (by rw [h])

/-- The powers 1, 2, …, 2^q suffice at every order above the lower construction. -/
theorem odd_upper (q k N : Nat) (hq : 2 ≤ q) (hk : k % 2 = 1)
    (hlarge : 2^q+1 ≤ k) (hN : 2^(q-1)*(k-1)+1 ≤ N) (p : Nat → Fin q) :
    Contains (coloring (N := N) p) k := by
  obtain ⟨i, j, hij, hc⟩ := pigeonhole (fun i => p (2^i.val))
  let a := 2^i.val
  let b := 2^(j.val-i.val)
  let r := (k-b+1)/2
  have hj : j.val ≤ q := by have := j.isLt; omega
  have hab : a*b = 2^j.val := by
    dsimp [a, b]
    rw [← Nat.pow_add, show i.val+(j.val-i.val) = j.val by omega]
  have hb' : b = 2*2^(j.val-i.val-1) := by
    dsimp [b]
    rw [← Nat.pow_succ', show (j.val-i.val-1).succ = j.val-i.val by omega]
  have hb : 2 ≤ b := by
    have hp : 0 < 2^(j.val-i.val-1) := Nat.pow_pos (by decide)
    omega
  have hbq : b ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hlen : 2*r+b-1 = k := by dsimp [r]; omega
  have hq2 : 2^q = 2*2^(q-1) := by
    rw [← Nat.pow_succ', show (q-1).succ = q by omega]
  have hq4 : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hdiam : 2*(a*b) ≤ N := by
    rw [hab]
    have hpow : 2^j.val ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hn := Nat.mul_le_mul_left (2^(q-1)) (show 4 ≤ k-1 by omega)
    rw [Nat.mul_comm _ 4] at hn
    omega
  have hj2 : 2^j.val = 2*2^(j.val-1) := by
    rw [← Nat.pow_succ', show (j.val-1).succ = j.val by omega]
  have hspan : a*(r*b) < N := by
    calc
      a*(r*b) = 2^(j.val-1)*(2*r) := by
        rw [show a*(r*b) = (a*b)*r by ac_rfl, hab, hj2]; ac_rfl
      _ ≤ 2^(q-1)*(k-1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (by omega)
      _ < N := by omega
  obtain ⟨z, hz⟩ := twoDistances a b r N (Nat.pow_pos (by decide)) hb hr hspan hdiam
  rw [← hlen]
  exact contains_of_distances p a (a*b) z hz (by rw [hab]; exact hc)

/-- An avoiding coloring at the last non-forcing order, and forcing at every larger order. -/
theorem odd_exact (q k : Nat) (hq : 2 ≤ q) (hk : k % 2 = 1) (hlarge : 2^q+1 ≤ k) :
    (∃ p : Nat → Fin q, Avoids (coloring (N := 2^(q-1)*(k-1)) p) k) ∧
    (∀ N, 2^(q-1)*(k-1)+1 ≤ N → ∀ p : Nat → Fin q, Contains (coloring (N := N) p) k) := by
  have hk₃ : 3 ≤ k := by
    have h₄ : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    omega
  exact ⟨⟨valuationPalette q (by omega), odd_lower q k hq hk hk₃⟩,
    fun N hN p => odd_upper q k N hq hk hlarge hN p⟩

theorem twoColor_odd_upper (hk : k % 2 = 1) (hlarge : 5 ≤ k) (hN : 2*k-1 ≤ N)
    (p : Nat → Fin 2) : Contains (coloring (N := N) p) k :=
  odd_upper 2 k N (by decide) hk hlarge (by change 2*(k-1)+1 ≤ N; omega) p

theorem threeColor_large_odd_upper (hk : k % 2 = 1) (hlarge : 9 ≤ k) (hN : 4*k-3 ≤ N)
    (p : Nat → Fin 3) : Contains (coloring (N := N) p) k :=
  odd_upper 3 k N (by decide) hk hlarge (by change 4*(k-1)+1 ≤ N; omega) p

end CirculantRamsey
