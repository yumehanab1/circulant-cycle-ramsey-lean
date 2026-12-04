import CirculantRamsey.Core

namespace CirculantRamsey
open Circulant

private def squareVertex (a b : Nat) (i : Fin 4) : Nat :=
  if i = 0 then 0 else if i = 1 then a else if i = 2 then a+b else b

private theorem square (ha : 0 < a) (hab : a < b) (hd : 2*b ≤ N) :
    ∃ z : Cycle N 4, ∀ i, distance (z.vertex i) (z.vertex (next i)) = a ∨
      distance (z.vertex i) (z.vertex (next i)) = b := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨ofNat (squareVertex a b) (fun i => ?_) (fun i j e => ?_), fun i => ?_⟩
  · rcases cases4 i with rfl | rfl | rfl | rfl <;> change _ < N <;>
      simp [squareVertex] <;> omega
  · rcases cases4 i with rfl | rfl | rfl | rfl <;> rcases cases4 j with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [squareVertex] at e; omega)
  · rcases cases4 i with rfl | rfl | rfl | rfl
    · left; apply distance_of_gap _ _ _ (by omega); change gap 0 a = a; simp [gap]
    · right; apply distance_of_gap _ _ _ hd; change gap a (a+b) = b; unfold gap; omega
    · left; apply distance_of_gap _ _ _ (by omega); change gap (a+b) b = a; unfold gap; omega
    · right; apply distance_of_gap _ _ _ hd; change gap b 0 = b; simp [gap]

theorem C4_upper (_hq : 1 ≤ q) (hN : 2*q+2 ≤ N) (p : Nat → Fin q) :
    Contains (coloring (N := N) p) 4 := by
  obtain ⟨i,j,hij,e⟩ := pigeonhole (fun i => p (i.val+1))
  have := j.isLt
  obtain ⟨z,hz⟩ := square (N := N) (a := i.val+1) (b := j.val+1) (by omega) (by omega) (by omega)
  exact contains_of_distances p _ _ z hz e

private def step {N : Nat} (d : Nat) (x : Fin N) : Nat := (x.val+d)%N

private theorem step_choices (u v : Fin N) (hd : distance u v = d) (hp : 0 < d) :
    step d u = v.val ∨ step d v = u.val := by
  have hu := u.isLt
  have hv := v.isLt
  unfold step distance gap at *
  by_cases huv : u.val ≤ v.val
  · by_cases hl : v.val-u.val ≤ N-(v.val-u.val)
    · left
      have e : u.val+d = v.val := by omega
      rw [e, Nat.mod_eq_of_lt hv]
    · right
      have e : v.val+d = u.val+N := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · by_cases hl : u.val-v.val ≤ N-(u.val-v.val)
    · right
      have e : v.val+d = u.val := by omega
      rw [e, Nat.mod_eq_of_lt hu]
    · left
      have e : u.val+d = v.val+N := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private theorem no_single_distance_square (ho : N%2 = 1) (hd : 0 < d) (hdiam : 2*d ≤ N)
    (z : Cycle N 4) (hs : ∀ i, distance (z.vertex i) (z.vertex (next i)) = d) : False := by
  let x := z.vertex 0
  let y := z.vertex 1
  let u := z.vertex 2
  let v := z.vertex 3
  have hxy : step d x = y.val ∨ step d y = x.val := step_choices x y (hs 0) hd
  have hyu : step d y = u.val ∨ step d u = y.val := step_choices y u (hs 1) hd
  have huv : step d u = v.val ∨ step d v = u.val := step_choices u v (hs 2) hd
  have hvx : step d v = x.val ∨ step d x = v.val := step_choices v x (hs 3) hd
  have hxu : x.val ≠ u.val := fun e => (by decide : (0 : Fin 4) ≠ 2) (z.simple (Fin.ext e))
  have hyv : y.val ≠ v.val := fun e => (by decide : (1 : Fin 4) ≠ 3) (z.simple (Fin.ext e))
  have noReturn (a b c e : Fin N) (hab : step d a = b.val) (hbc : step d b = c.val)
      (hce : step d c = e.val) (hea : step d e = a.val) : False := by
    have h₁ : (a.val+4*d)%N = a.val := by
      rw [show a.val+4*d = a.val+d+d+d+d by omega]
      unfold step at hab hbc hce hea
      rw [← Nat.mod_add_mod (a.val+d+d+d) N, ← Nat.mod_add_mod (a.val+d+d) N,
        ← Nat.mod_add_mod (a.val+d) N, hab, hbc, hce, hea]
    have h₂ : (4*d)%N = 0 := by
      have eq := Nat.mod_add_div (a.val+4*d) N
      rw [h₁] at eq
      exact Nat.mod_eq_zero_of_dvd ⟨(a.val+4*d)/N, by omega⟩
    have h₃ : 4*d < 2*N := by omega
    by_cases h : 4*d < N
    · rw [Nat.mod_eq_of_lt h] at h₂; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h₂; omega
  rcases hxy with hxy | hyx <;> rcases hyu with hyu | huy <;>
    rcases huv with huv | hvu <;> rcases hvx with hvx | hxv <;>
    first
    | exact noReturn x y u v hxy hyu huv hvx
    | exact noReturn x v u y hxv hvu huy hyx
    | exact hxu (hyx.symm.trans hyu)
    | exact hxu (hvx.symm.trans hvu)
    | exact hyv (hxy.symm.trans hxv)
    | exact hyv (huy.symm.trans huv)

/-- Distances 1 through q have distinct colors at order 2q+1. -/
def squarePalette (q : Nat) (hq : 0 < q) (d : Nat) : Fin q :=
  ⟨(d-1)%q, Nat.mod_lt _ hq⟩

theorem C4_lower (hq : 1 ≤ q) :
    Avoids (coloring (N := 2*q+1) (squarePalette q (by omega))) 4 := by
  rintro ⟨z,c,hc⟩
  have hd (i : Fin 4) : 0 < distance (z.vertex i) (z.vertex (next i)) :=
    distance_pos (fun e => (show ∀ j : Fin 4, j ≠ next j by decide) i (z.simple e))
  have hb (i : Fin 4) := distance_bound (z.vertex i) (z.vertex (next i))
  have eq (i : Fin 4) : distance (z.vertex i) (z.vertex (next i)) = c.val+1 := by
    have h := congrArg Fin.val (hc i)
    change (distance (z.vertex i) (z.vertex (next i))-1)%q = c.val at h
    have := hd i
    have := hb i
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hdiam := hb 0
  rw [eq 0] at hdiam
  exact no_single_distance_square (by omega) (by omega) hdiam z eq

/-- The avoiding order and the forcing tail give the exact square threshold. -/
theorem C4_exact (hq : 1 ≤ q) :
    (∃ p : Nat → Fin q, Avoids (coloring (N := 2*q+1) p) 4) ∧
    (∀ N, 2*q+2 ≤ N → ∀ p : Nat → Fin q, Contains (coloring (N := N) p) 4) :=
  ⟨⟨squarePalette q (by omega), C4_lower hq⟩, fun _ hN p => C4_upper hq hN p⟩

/-- Two parallel rows of m vertices, joined at their endpoints. -/
private def rectangleVertex (m a b i : Nat) : Nat :=
  if i < m then i*a else (2*m-1-i)*a+b

theorem coprime_rectangle (hm : 2 ≤ m) (ha : 1 < a) (hab : a < b)
    (hgcd : Nat.gcd a b = 1) (hspan : (m-1)*a+b < N) (hdiam : 2*b ≤ N) :
    ∃ z : Cycle N (2*m), ∀ i, distance (z.vertex i) (z.vertex (next i)) = a ∨
      distance (z.vertex i) (z.vertex (next i)) = b := by
  have hrem : b%a ≠ 0 := by
    intro e
    have h := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero e)
    omega
  have bound (i : Fin (2*m)) : rectangleVertex m a b i.val < N := by
    have := i.isLt
    unfold rectangleVertex
    split
    · have := Nat.mul_le_mul_right a (show i.val ≤ m-1 by omega)
      omega
    · have := Nat.mul_le_mul_right a (show 2*m-1-i.val ≤ m-1 by omega)
      omega
  have inj : Injective (fun i : Fin (2*m) => rectangleVertex m a b i.val) := by
    intro i j e
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    change rectangleVertex m a b i.val = rectangleVertex m a b j.val at e
    unfold rectangleVertex at e
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
      simp only [hi, hj, ite_true, ite_false] at e
    · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) e
    · have h := congrArg (· % a) e
      simp [Nat.add_mod, Nat.mul_mod_left] at h
      omega
    · have h := congrArg (· % a) e
      simp [Nat.add_mod, Nat.mul_mod_left] at h
      omega
    · have e' : (2*m-1-i.val)*a = (2*m-1-j.val)*a := by omega
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) e'
      omega
  refine ⟨ofNat (fun i => rectangleVertex m a b i.val) bound inj, fun i => ?_⟩
  have edge : gap (rectangleVertex m a b i.val) (rectangleVertex m a b (next i).val) = a ∨
      gap (rectangleVertex m a b i.val) (rectangleVertex m a b (next i).val) = b := by
    have hi := i.isLt
    rw [next_val]
    by_cases hn : i.val+1 < 2*m
    · rw [ite_eq_left hn]
      by_cases h₁ : i.val+1 < m
      · left
        rw [rectangleVertex, ite_eq_left (by omega), rectangleVertex, ite_eq_left h₁,
          Nat.add_mul, Nat.one_mul]
        unfold gap; omega
      · by_cases h₂ : i.val < m
        · right
          rw [rectangleVertex, ite_eq_left h₂, rectangleVertex, ite_eq_right h₁,
            show 2*m-1-(i.val+1) = i.val by omega]
          unfold gap; omega
        · left
          rw [rectangleVertex, ite_eq_right h₂, rectangleVertex, ite_eq_right h₁,
            show 2*m-1-i.val = (2*m-1-(i.val+1))+1 by omega, Nat.add_mul, Nat.one_mul]
          unfold gap; omega
    · right
      rw [ite_eq_right hn, rectangleVertex, ite_eq_right (by omega), rectangleVertex,
        ite_eq_left (by omega), show 2*m-1-i.val = 0 by omega, Nat.zero_mul, Nat.zero_add]
      simp [gap]
  rcases edge with h | h
  · exact Or.inl (distance_of_gap _ _ h (by omega))
  · exact Or.inr (distance_of_gap _ _ h hdiam)

theorem coprime_palette_even_upper {q m N : Nat} (hq : 1 ≤ q) (hm : 2 ≤ m)
    (a : Fin (q+1) → Nat) (ha : ∀ i, 1 < a i)
    (inc : ∀ i j, i.val < j.val → a i < a j)
    (cop : ∀ i j, i.val < j.val → Nat.gcd (a i) (a j) = 1)
    (hN : max ((m-1)*a ⟨q-1, by omega⟩ + a (Fin.last q)) (2*a (Fin.last q)-1) < N)
    (p : Nat → Fin q) : Contains (coloring (N := N) p) (2*m) := by
  obtain ⟨i,j,hij,e⟩ := pigeonhole (fun i => p (a i))
  have hj := j.isLt
  have hi₀ : a i ≤ a ⟨q-1, by omega⟩ := by
    by_cases he : i.val = q-1
    · rw [show i = ⟨q-1, by omega⟩ from Fin.ext he]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (inc _ _ (by change i.val < q-1; omega))
  have hj₀ : a j ≤ a (Fin.last q) := by
    by_cases he : j.val = q
    · rw [show j = Fin.last q from Fin.ext he]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (inc _ _ (by change j.val < q; omega))
  have hp := Nat.mul_le_mul_left (m-1) hi₀
  have h₁ := Nat.le_max_left ((m-1)*a ⟨q-1, by omega⟩+a (Fin.last q)) (2*a (Fin.last q)-1)
  have h₂ := Nat.le_max_right ((m-1)*a ⟨q-1, by omega⟩+a (Fin.last q)) (2*a (Fin.last q)-1)
  obtain ⟨z,hz⟩ := coprime_rectangle hm (ha i) (inc i j hij) (cop i j hij) (N := N) (by omega) (by omega)
  exact contains_of_distances p _ _ z hz e

private def evenDistances (i : Fin 4) : Nat := (⟨#[2,3,5,7], rfl⟩ : Vector Nat 4).get i

theorem threeColor_even_upper (hm : 2 ≤ m) (hN : 5*m+3 ≤ N) (p : Nat → Fin 3) :
    Contains (coloring (N := N) p) (2*m) := by
  by_cases he : m = 2
  · subst m
    exact C4_upper (by decide) (by omega) p
  apply coprime_palette_even_upper (by decide : 1 ≤ 3) hm evenDistances
    (by decide) (by decide) (by decide) _ p
  change max ((m-1)*5+7) (2*7-1) < N
  omega

end CirculantRamsey
