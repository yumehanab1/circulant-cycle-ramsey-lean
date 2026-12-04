import CirculantRamsey.Lower
import CirculantRamsey.PowersOfTwo

namespace CirculantRamsey
open Circulant

private theorem explicit {k M N : Nat} (hN : M ≤ N) (v : Vector Nat k)
    (ds : List Nat) (c : Nat) (bound : ∀ i : Fin k, v.get i < M)
    (inj : ∀ i j : Fin k, v.get i = v.get j → i = j)
    (diam : ∀ d : Fin M, d.val ∈ ds → 2*d.val ≤ M)
    (edges : ∀ i : Fin k, gap (v.get i) (v.get (next i)) ∈ ds)
    {p : Nat → Fin 3} (mono : ∀ d ∈ ds, p d = p c) : Contains (coloring (N := N) p) k := by
  let z := ofNat v.get (fun i => Nat.lt_of_lt_of_le (bound i) hN) (fun _ _ h => inj _ _ h)
  refine ⟨z, p c, fun i => ?_⟩
  let d := gap (v.get i) (v.get (next i))
  have hd : d < M := by
    have := bound i
    have := bound (next i)
    dsimp [d, gap]
    omega
  have he : distance (z.vertex i) (z.vertex (next i)) = d :=
    distance_of_gap _ _ rfl (Nat.le_trans (diam ⟨d, hd⟩ (edges i)) hN)
  exact (congrArg p he).trans (mono d (edges i))

private theorem colorCases (a b c d : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  have inject : ∀ x y : Fin 3, x.val = y.val → x = y := fun _ _ => Fin.ext
  by_cases ha : d = a
  · exact Or.inl ha
  by_cases hb : d = b
  · exact Or.inr (Or.inl hb)
  by_cases hc : d = c
  · exact Or.inr (Or.inr hc)
  have h (x y : Fin 3) (hne : x ≠ y) : x.val ≠ y.val := fun e => hne (inject _ _ e)
  have := h a b hab
  have := h a c hac
  have := h b c hbc
  have := h d a ha
  have := h d b hb
  have := h d c hc
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  omega

theorem threeColor_C5 (hN : 17 ≤ N) (p : Nat → Fin 3) :
    Contains (coloring (N := N) p) 5 := by
  classical
  apply Classical.byContradiction
  intro h
  have h12 (e2 : p 1 = p 2) : False :=
    h (explicit hN ⟨#[0, 2, 4, 3, 1], rfl⟩ [1, 2] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h14 (e4 : p 1 = p 4) : False :=
    h (explicit hN ⟨#[0, 4, 3, 2, 1], rfl⟩ [1, 4] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h24 (e4 : p 2 = p 4) : False :=
    h (explicit hN ⟨#[0, 4, 8, 6, 2], rfl⟩ [2, 4] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h28 (e8 : p 2 = p 8) : False :=
    h (explicit hN ⟨#[0, 8, 6, 4, 2], rfl⟩ [2, 8] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h48 (e8 : p 4 = p 8) : False :=
    h (explicit hN ⟨#[0, 8, 16, 12, 4], rfl⟩ [4, 8] 4
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h138 (e3 : p 1 = p 3) (e8 : p 1 = p 8) : False :=
    h (explicit hN ⟨#[0, 8, 5, 2, 1], rfl⟩ [1, 3, 8] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h23 (e3 : p 2 = p 3) : False :=
    h (explicit hN ⟨#[0, 3, 6, 4, 2], rfl⟩ [2, 3] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h158 (e5 : p 1 = p 5) (e8 : p 1 = p 8) : False :=
    h (explicit hN ⟨#[0, 8, 3, 2, 1], rfl⟩ [1, 5, 8] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h345 (e4 : p 3 = p 4) (e5 : p 3 = p 5) : False :=
    h (explicit hN ⟨#[0, 5, 10, 6, 3], rfl⟩ [3, 4, 5] 3
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h36 (e6 : p 3 = p 6) : False :=
    h (explicit hN ⟨#[0, 6, 12, 9, 3], rfl⟩ [3, 6] 3
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h256 (e5 : p 2 = p 5) (e6 : p 2 = p 6) : False :=
    h (explicit hN ⟨#[0, 6, 8, 10, 5], rfl⟩ [2, 5, 6] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h167 (e6 : p 1 = p 6) (e7 : p 1 = p 7) : False :=
    h (explicit hN ⟨#[0, 7, 8, 2, 1], rfl⟩ [1, 6, 7] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h257 (e5 : p 2 = p 5) (e7 : p 2 = p 7) : False :=
    h (explicit hN ⟨#[0, 7, 9, 4, 2], rfl⟩ [2, 5, 7] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h347 (e4 : p 3 = p 4) (e7 : p 3 = p 7) : False :=
    h (explicit hN ⟨#[0, 7, 10, 6, 3], rfl⟩ [3, 4, 7] 3
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have colors (d : Nat) := colorCases (p 1) (p 2) (p 4) (p d) h12 h14 h24
  have e8 : p 8 = p 1 := by
    rcases colors 8 with e | e | e
    · exact e
    · exact (h28 e.symm).elim
    · exact (h48 e.symm).elim
  have e3 : p 3 = p 4 := by
    rcases colors 3 with e | e | e
    · exact (h138 e.symm e8.symm).elim
    · exact (h23 e.symm).elim
    · exact e
  have e5 : p 5 = p 2 := by
    rcases colors 5 with e | e | e
    · exact (h158 e.symm e8.symm).elim
    · exact e
    · exact (h345 e3 (e3.trans e.symm)).elim
  have e6 : p 6 = p 1 := by
    rcases colors 6 with e | e | e
    · exact e
    · exact (h256 e5.symm e.symm).elim
    · exact (h36 (e3.trans e.symm)).elim
  rcases colors 7 with e | e | e
  · exact h167 e6.symm e.symm
  · exact h257 e5.symm e.symm
  · exact h347 e3 (e3.trans e.symm)


theorem threeColor_C7 (hN : 25 ≤ N) (p : Nat → Fin 3) :
    Contains (coloring (N := N) p) 7 := by
  classical
  apply Classical.byContradiction
  intro h
  have h12 (e2 : p 1 = p 2) : False :=
    h (explicit hN ⟨#[0, 1, 3, 5, 6, 4, 2], rfl⟩ [1, 2] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h14 (e4 : p 1 = p 4) : False :=
    h (explicit hN ⟨#[0, 1, 2, 3, 7, 8, 4], rfl⟩ [1, 4] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h24 (e4 : p 2 = p 4) : False :=
    h (explicit hN ⟨#[0, 2, 6, 10, 12, 8, 4], rfl⟩ [2, 4] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h28 (e8 : p 2 = p 8) : False :=
    h (explicit hN ⟨#[0, 2, 4, 6, 14, 16, 8], rfl⟩ [2, 8] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h48 (e8 : p 4 = p 8) : False :=
    h (explicit hN ⟨#[0, 4, 12, 20, 24, 16, 8], rfl⟩ [4, 8] 4
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h138 (e3 : p 1 = p 3) (e8 : p 1 = p 8) : False :=
    h (explicit hN ⟨#[0, 1, 2, 3, 4, 5, 8], rfl⟩ [1, 3, 8] 1
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h23 (e3 : p 2 = p 3) : False :=
    h (explicit hN ⟨#[0, 2, 4, 6, 8, 5, 3], rfl⟩ [2, 3] 2
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have h34 (e4 : p 3 = p 4) : False :=
    h (explicit hN ⟨#[0, 3, 6, 9, 12, 8, 4], rfl⟩ [3, 4] 3
      (by decide) (by decide) (by decide) (by decide) (fun d hd => by
        simp at hd
        rcases hd with rfl | rfl <;> first | rfl | assumption | symm; assumption))
  have colors (d : Nat) := colorCases (p 1) (p 2) (p 4) (p d) h12 h14 h24
  have e8 : p 8 = p 1 := by
    rcases colors 8 with e | e | e
    · exact e
    · exact (h28 e.symm).elim
    · exact (h48 e.symm).elim
  rcases colors 3 with e | e | e
  · exact h138 e.symm e8.symm
  · exact h23 e.symm
  · exact h34 e


theorem threeColor_odd_complete (hk : k % 2 = 1) (hk₅ : 5 ≤ k) :
    (∃ p : Nat → Fin 3, Avoids (coloring (N := 4*k-4) p) k) ∧
    (∀ N, 4*k-3 ≤ N → ∀ p : Nat → Fin 3, Contains (coloring (N := N) p) k) := by
  constructor
  · refine ⟨valuationPalette 3 (by decide), ?_⟩
    have h := odd_lower 3 k (by decide) hk (by omega)
    have e : 2^(3-1)*(k-1) = 4*k-4 := by omega
    rwa [e] at h
  · intro N hN p
    by_cases h₅ : k = 5
    · subst k; exact threeColor_C5 hN p
    by_cases h₇ : k = 7
    · subst k; exact threeColor_C7 hN p
    exact threeColor_large_odd_upper hk (by omega) hN p

def trianglePalette (d : Nat) : Fin 3 := #[0, 0, 1, 1, 0, 2, 2, 0][d]?.getD 0

private theorem triangleCheck : ∀ a b c : Fin 14,
    a ≠ b → b ≠ c → a ≠ c →
    ¬ (coloring trianglePalette a b = coloring trianglePalette b c ∧
       coloring trianglePalette b c = coloring trianglePalette c a) := by decide

theorem threeColor_C3_at14 : Avoids (coloring (N := 14) trianglePalette) 3 := by
  rintro ⟨z, c, h⟩
  have ne (i j : Fin 3) (hne : i ≠ j) : z.vertex i ≠ z.vertex j := fun e => hne (z.simple e)
  exact triangleCheck (z.vertex 0) (z.vertex 1) (z.vertex 2) (ne 0 1 (by decide))
    (ne 1 2 (by decide)) (ne 0 2 (by decide))
    ⟨(h 0).trans (h 1).symm, (h 1).trans (h 2).symm⟩

end CirculantRamsey
