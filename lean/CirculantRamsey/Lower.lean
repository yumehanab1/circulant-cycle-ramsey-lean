import CirculantRamsey.Core

namespace CirculantRamsey
open Circulant

/-- The capped 2-adic valuation, with zero assigned the cap. -/
def v2Cap : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, d => if d%2 = 0 then 1 + v2Cap s (d/2) else 0

private theorem v2Cap_le (s d : Nat) : v2Cap s d ≤ s := by
  induction s generalizing d with
  | zero => simp [v2Cap]
  | succ s ih =>
    unfold v2Cap
    split
    · have := ih (d/2)
      omega
    · omega

theorem pow_dvd_iff_v2Cap {s j d : Nat} (hj : j ≤ s) :
    2^j ∣ d ↔ j ≤ v2Cap s d := by
  induction s generalizing j d with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [v2Cap]
  | succ s ih =>
    cases j with
    | zero => simp
    | succ j =>
      by_cases h : d%2 = 0
      · simp only [v2Cap, h, ite_true]
        have e : d = 2*(d/2) := by omega
        have he : (2^j.succ ∣ d) ↔ 2^j ∣ d/2 := by
          conv => lhs; rw [Nat.pow_succ', e]
          exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)
        rw [he, ih (by omega : j ≤ s)]
        omega
      · simp only [v2Cap, h, ite_false]
        rw [iff_false_intro (by omega : ¬ j+1 ≤ 0), iff_false]
        intro hd
        have h₂ : 2 ∣ d := Nat.dvd_trans (by rw [Nat.pow_succ']; exact Nat.dvd_mul_right ..) hd
        exact h (Nat.mod_eq_zero_of_dvd h₂)

def valuationPalette (q : Nat) (hq : 0 < q) (d : Nat) : Fin q :=
  ⟨v2Cap (q-1) d, by have := v2Cap_le (q-1) d; omega⟩

private theorem gap_residue {N a : Nat} (ha : 0 < a) (u v : Fin N)
    (hN : N % (2*a) = 0) (hd : distance u v % (2*a) = a) :
    gap u.val v.val % (2*a) = a := by
  have hg : gap u.val v.val ≤ N := by
    have := u.isLt; have := v.isLt; unfold gap; omega
  unfold distance at hd
  by_cases h : gap u.val v.val ≤ N - gap u.val v.val
  · simpa [Nat.min_eq_left h] using hd
  · rw [Nat.min_eq_right (by omega)] at hd
    have e := Nat.add_mod (gap u.val v.val) (N-gap u.val v.val) (2*a)
    rw [show gap u.val v.val + (N-gap u.val v.val) = N by omega, hN, hd] at e
    have hb := Nat.mod_lt (gap u.val v.val) (show 0 < 2*a by omega)
    by_cases hlt : gap u.val v.val % (2*a) + a < 2*a
    · rw [Nat.mod_eq_of_lt hlt] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega

private theorem same_residue {N a : Nat} (u v : Fin N)
    (hN : a ∣ N) (hd : a ∣ distance u v) : u.val % a = v.val % a := by
  have hg : gap u.val v.val ≤ N := by
    have := u.isLt; have := v.isLt; unfold gap; omega
  have hgap : a ∣ gap u.val v.val := by
    unfold distance at hd
    by_cases h : gap u.val v.val ≤ N-gap u.val v.val
    · simpa [Nat.min_eq_left h] using hd
    · rw [Nat.min_eq_right (by omega)] at hd
      exact (Nat.dvd_sub_iff_right hg hN).mp hd
  have he := Nat.mod_eq_zero_of_dvd hgap
  by_cases h : u.val ≤ v.val
  · have e : v.val = u.val + gap u.val v.val := by unfold gap; omega
    conv => rhs; rw [e]
    rw [Nat.add_mod, he, Nat.add_zero, Nat.mod_mod]
  · have e : u.val = v.val + gap u.val v.val := by unfold gap; omega
    conv => lhs; rw [e]
    rw [Nat.add_mod, he, Nat.add_zero, Nat.mod_mod]

private theorem flip_of_add {a x g : Nat} (ha : 0 < a) (hg : g%(2*a) = a) :
    (x/a)%2 ≠ ((x+g)/a)%2 := by
  have hmod := Nat.add_mod x g (2*a)
  rw [hg] at hmod
  have h₁ := Nat.mod_lt x (show 0 < 2*a by omega)
  have q₁ := Nat.mod_mul_right_div_self x a 2
  have q₂ := Nat.mod_mul_right_div_self (x+g) a 2
  rw [Nat.mul_comm a 2] at q₁ q₂
  rw [hmod] at q₂
  have classify (t : Nat) (ht : t < 2*a) : t/a = if t < a then 0 else 1 := by
    split
    · exact Nat.div_eq_of_lt (by omega)
    · have h := Nat.mod_add_div t a
      have hm := Nat.mod_lt t ha
      have hl : t / a < 2 := (Nat.div_lt_iff_lt_mul ha).2 (by omega)
      have hp : 0 < t/a := Nat.div_pos (by omega) ha
      omega
  rw [classify _ h₁] at q₁
  rw [classify _ (Nat.mod_lt _ (by omega : 0 < 2*a))] at q₂
  by_cases h : x%(2*a) < a
  · have hlt : x%(2*a)+a < 2*a := by omega
    rw [Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)] at q₂
    rw [ite_eq_left h] at q₁
    omega
  · have e : (x%(2*a)+a)%(2*a) = x%(2*a)+a-2*a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e, ite_eq_left (by omega)] at q₂
    rw [ite_eq_right h] at q₁
    omega

private theorem flip_residue {N a : Nat} (ha : 0 < a) (u v : Fin N)
    (hN : N%(2*a) = 0) (hd : distance u v%(2*a) = a) :
    (u.val/a)%2 ≠ (v.val/a)%2 := by
  have hg := gap_residue ha u v hN hd
  by_cases h : u.val ≤ v.val
  · have e : u.val + gap u.val v.val = v.val := by unfold gap; omega
    simpa only [e] using flip_of_add (x := u.val) ha hg
  · have e : v.val + gap u.val v.val = u.val := by unfold gap; omega
    exact Ne.symm (by simpa only [e] using flip_of_add (x := v.val) ha hg)

private theorem odd_no_flip {k : Nat} (hk : k%2 = 1) (f : Fin k → Nat)
    (hb : ∀ i, f i < 2) (he : ∀ i, f i ≠ f (next i)) : False := by
  have hp : 0 < k := by omega
  have walk : ∀ (i : Nat) (hi : i < k), f ⟨i, hi⟩ = (f ⟨0, hp⟩ + i)%2 := by
    intro i
    induction i with
    | zero => intro hi; exact (Nat.mod_eq_of_lt (hb ⟨0, hp⟩)).symm
    | succ i ih =>
      intro hi
      have hd : i < k := by omega
      have hn : next (⟨i, hd⟩ : Fin k) = ⟨i+1, hi⟩ := Fin.ext (by rw [next_val, ite_eq_left hi])
      have h := he ⟨i, hd⟩
      rw [hn, ih hd] at h
      have h₀ := hb ⟨i+1, hi⟩
      omega
  let last : Fin k := ⟨k-1, by omega⟩
  have hn : next last = ⟨0, hp⟩ := Fin.ext (by rw [next_val, ite_eq_right (by dsimp [last]; omega)])
  have h := he last
  rw [hn, walk (k-1) last.isLt] at h
  have h₀ := hb ⟨0, hp⟩
  omega

/-- At order 2^(q-1)(k-1), all the lower valuation classes are bipartite;
    the capped class stays inside a residue fiber of size k-1. -/
theorem odd_lower (q k : Nat) (hq : 2 ≤ q) (hk : k%2 = 1) (hk₃ : 3 ≤ k) :
    Avoids (coloring (N := 2^(q-1)*(k-1)) (valuationPalette q (by omega))) k := by
  rintro ⟨z, c, hc⟩
  have hcj : ∀ i, v2Cap (q-1) (distance (z.vertex i) (z.vertex (next i))) = c.val :=
    fun i => congrArg Fin.val (hc i)
  have hcp := c.isLt
  by_cases h : c.val = q-1
  · let a := 2^(q-1)
    have ha : 0 < a := Nat.pow_pos (by decide)
    let f (i : Fin k) := (z.vertex i).val
    have he : ∀ i, f i%a = f (next i)%a := by
      intro i
      apply same_residue _ _ (Nat.dvd_mul_right ..)
      exact (pow_dvd_iff_v2Cap (Nat.le_refl (q-1))).2 (by simp [hcj, h])
    have all : ∀ (i : Nat) (hi : i < k), f ⟨i, hi⟩%a = f ⟨0, by omega⟩%a := by
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro hi
        have hd : i < k := by omega
        have hn : next (⟨i, hd⟩ : Fin k) = ⟨i+1, hi⟩ := Fin.ext (by rw [next_val, ite_eq_left hi])
        rw [← hn, ← he, ih hd]
    let g (i : Fin k) : Fin (k-1) := ⟨f i/a, (Nat.div_lt_iff_lt_mul ha).2 (by
      rw [Nat.mul_comm]; exact (z.vertex i).isLt)⟩
    have hinj : Injective g := by
      intro i j e
      apply z.simple
      apply Fin.ext
      have hq' : f i/a = f j/a := congrArg Fin.val e
      have hr' : f i%a = f j%a := (all _ i.isLt).trans (all _ j.isLt).symm
      exact (Nat.mod_add_div (f i) a).symm.trans (by rw [hq', hr', Nat.mod_add_div])
    have := fin_injective_le hinj
    omega
  · let a := 2^c.val
    have ha : 0 < a := Nat.pow_pos (by decide)
    have hpow : 2^(c.val+1) = 2*a := Nat.pow_succ' ..
    have hN : (2^(q-1)*(k-1))%(2*a) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [← hpow]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    apply odd_no_flip hk (fun i => ((z.vertex i).val/a)%2) (fun _ => Nat.mod_lt _ (by decide))
    intro i
    apply flip_residue ha _ _ hN
    let d := distance (z.vertex i) (z.vertex (next i))
    have hl : a ∣ d := (pow_dvd_iff_v2Cap (s := q-1) (j := c.val) (by omega)).2 (by change c.val ≤ v2Cap (q-1) d; rw [hcj]; exact Nat.le_refl _)
    have hh : ¬ (2*a ∣ d) := by
      rw [← hpow, pow_dvd_iff_v2Cap (s := q-1) (by omega)]
      change ¬ c.val+1 ≤ v2Cap (q-1) d
      rw [hcj]
      omega
    change d%(2*a) = a
    rw [Nat.mul_comm 2 a, Nat.mod_mul, Nat.mod_eq_zero_of_dvd hl, Nat.zero_add]
    have hd₂ : d/a%2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hz : d/a%2 = 0
    · exfalso
      apply hh
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mul_comm 2 a, Nat.mod_mul, Nat.mod_eq_zero_of_dvd hl, hz, Nat.mul_zero, Nat.add_zero]
    · rw [show d/a%2 = 1 by omega, Nat.mul_one]

end CirculantRamsey
