import CirculantRamsey.PowersOfTwo

namespace CirculantRamsey
open Circulant

private abbrev OnPair (N k a b : Nat) :=
  ∃ z : Cycle N k, ∀ i, distance (z.vertex i) (z.vertex (next i)) = a ∨
    distance (z.vertex i) (z.vertex (next i)) = b

private theorem flatWalk {v : Nat → Nat} (bound : ∀ i < k, v i < N)
    (inj : Injective (fun i : Fin k => v i.val))
    (edges : ∀ i : Fin k, gap (v i.val) (v (next i).val) = a ∨ gap (v i.val) (v (next i).val) = b)
    (ha : 2*a ≤ N) (hb : 2*b ≤ N) : OnPair N k a b := by
  refine ⟨ofNat (fun i => v i.val) (fun i => bound _ i.isLt) inj, fun i => ?_⟩
  rcases edges i with h | h
  · exact Or.inl (distance_of_gap _ _ h ha)
  · exact Or.inr (distance_of_gap _ _ h hb)

private theorem windingWalk {v : Nat → Nat} (v0 : v 0 = 0) (vk : v k = N)
    (bound : ∀ i < k, v i < N) (inj : Injective (fun i : Fin k => v i.val))
    (edges : ∀ i < k, gap (v i) (v (i+1)) = a ∨ gap (v i) (v (i+1)) = b)
    (ha : 2*a ≤ N) (hb : 2*b ≤ N) : OnPair N k a b := by
  refine ⟨ofNat (fun i => v i.val) (fun i => bound _ i.isLt) inj, fun i => ?_⟩
  have he := edges i.val i.isLt
  have hvi := bound i.val i.isLt
  change distance (⟨v i.val, _⟩ : Fin N) ⟨v (next i).val, _⟩ = a ∨ _
  by_cases h : i.val+1 < k
  · have hn : next i = ⟨i.val+1, h⟩ := Fin.ext (by rw [next_val, ite_eq_left h])
    rw [hn]
    rcases he with e | e
    · exact Or.inl (distance_of_gap _ _ e ha)
    · exact Or.inr (distance_of_gap _ _ e hb)
  · have hk : 0 < k := by have := i.isLt; omega
    have hn : next i = ⟨0, hk⟩ := Fin.ext (by rw [next_val, ite_eq_right h])
    rw [hn]
    rw [show i.val+1 = k by have := i.isLt; omega, vk] at he
    rcases he with e | e
    · left
      apply distance_of_wrap _ _ _ ha
      change gap (v i.val) (v 0) = N-a
      rw [v0]
      unfold gap at *
      omega
    · right
      apply distance_of_wrap _ _ _ hb
      change gap (v i.val) (v 0) = N-b
      rw [v0]
      unfold gap at *
      omega

private def parityVertex (b r i : Nat) : Nat :=
  if i ≤ b+r then 2*i else b+2*(b+2*r+1-i)

/-- Ascend on the even row, return on the odd row; the two joins have length b. -/
private theorem parityPair (hb : b%2 = 1) (hp : 2 ≤ b) (hn : 2*b+2*r < N) (hd : 2*b ≤ N) :
    OnPair N (b+2*r+2) 2 b := by
  apply flatWalk (v := parityVertex b r) _ _ _ (by omega) hd
  · intro i hi; unfold parityVertex; split <;> omega
  · intro i j e
    apply Fin.ext
    change parityVertex b r i.val = parityVertex b r j.val at e
    unfold parityVertex at e
    have := i.isLt
    have := j.isLt
    by_cases hi : i.val ≤ b+r <;> by_cases hj : j.val ≤ b+r <;>
      simp only [hi, hj, ite_true, ite_false] at e <;> omega
  · intro i
    have hi := i.isLt
    rw [next_val]
    by_cases hlast : i.val+1 < b+2*r+2
    · rw [ite_eq_left hlast]
      by_cases hrow : i.val < b+r
      · left
        rw [parityVertex, ite_eq_left (by omega), parityVertex, ite_eq_left (by omega)]
        unfold gap; omega
      · by_cases hjoin : i.val = b+r
        · right
          rw [parityVertex, ite_eq_left (by omega), parityVertex, ite_eq_right (by omega)]
          unfold gap; omega
        · left
          rw [parityVertex, ite_eq_right (by omega), parityVertex, ite_eq_right (by omega)]
          unfold gap; omega
    · right
      rw [ite_eq_right hlast, parityVertex, ite_eq_right (by omega), parityVertex, ite_eq_left (by omega)]
      unfold gap; omega

private theorem monotonePair {b r : Nat} (hb : 1 < b) (hr : r ≤ k)
    (hs : b*r + (k-r) = N) (hd : 2*b ≤ N) : OnPair N k 1 b := by
  let v (i : Nat) := b * min i r + (i-r)
  have succ (i : Nat) : v (i+1) = v i + (if i < r then b else 1) := by
    dsimp [v]
    by_cases h : i < r
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega : i ≤ r), ite_eq_left h, Nat.mul_add, Nat.mul_one]
      omega
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega : r ≤ i), ite_eq_right h]
      omega
  have inc {i j : Nat} (h : i < j) : v i < v j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [succ]
      by_cases e : i = j
      · subst i; split <;> omega
      · have hh := ih (by omega)
        omega
  have vk : v k = N := by simpa [v, Nat.min_eq_right hr] using hs
  apply windingWalk (v := v) (by simp [v]) vk (fun i h => vk ▸ inc h) _ _ (by omega) hd
  · intro i j e
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (Nat.ne_of_lt (inc h) e)
    · exact h
    · exact False.elim (Nat.ne_of_lt (inc h) e.symm)
  · intro i _
    rw [succ]
    split <;> simp [gap]

/-- For k = 3 mod 4: take +5,-1,+5, then the remaining +5 and +1 steps. -/
private def oneFiveVertex (r i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 then 5 else 4 + 5*min (i-2) r + (i-2-r)

private theorem oneFiveBend (hr : 1 ≤ r) (hlen : r+2 ≤ k) (hk : 3 ≤ k)
    (hs : 4+5*r+(k-2-r) = N) (hd : 10 ≤ N) : OnPair N k 1 5 := by
  have vk : oneFiveVertex r k = N := by
    rw [oneFiveVertex, ite_eq_right (by omega), ite_eq_right (by omega), Nat.min_eq_right (by omega)]
    exact hs
  have shape (i : Nat) : oneFiveVertex r i =
      if i = 0 then 0 else if i = 1 then 5 else if i ≤ r+2 then 5*i-6 else i+4*r+2 := by
    unfold oneFiveVertex
    by_cases h : i = 0 <;> by_cases h' : i = 1 <;> simp only [h,h',ite_true,ite_false]
    by_cases h'' : i ≤ r+2
    · rw [ite_eq_left h'', Nat.min_eq_left (by omega)]; omega
    · rw [ite_eq_right h'', Nat.min_eq_right (by omega)]; omega
  have bound (i : Nat) (hi : i < k) : oneFiveVertex r i < N := by
    rw [shape]
    split <;> try omega
    split <;> try omega
    split <;> omega
  apply windingWalk (v := oneFiveVertex r) (N := N) rfl vk bound _ _ (by omega) hd
  · intro i j e
    apply Fin.ext
    change oneFiveVertex r i.val = oneFiveVertex r j.val at e
    rw [shape, shape] at e
    by_cases h₁ : i.val = 0 <;> by_cases h₂ : j.val = 0 <;>
      by_cases h₃ : i.val = 1 <;> by_cases h₄ : j.val = 1 <;>
      by_cases h₅ : i.val ≤ r+2 <;> by_cases h₆ : j.val ≤ r+2 <;>
      simp [h₁,h₂,h₃,h₄,h₅,h₆] at e <;> omega
  · intro i _
    rw [shape, shape]
    by_cases h₁ : i = 0 <;> by_cases h₂ : i = 1 <;> by_cases h₃ : i+1 = 1 <;>
      by_cases h₄ : i ≤ r+2 <;> by_cases h₅ : i+1 ≤ r+2 <;>
      simp [h₁,h₂,h₃,h₄,h₅,gap] <;> omega

/-- Each +7,-5,+7 block advances nine, using only distinct interior points. -/
private def fiveSevenVertex (r p i : Nat) : Nat :=
  if i < 3*r then 9*(i/3) + (if i%3 = 1 then 7 else if i%3 = 2 then 2 else 0)
  else if i < 3*r+p then 9*r+7*(i-3*r) else 9*r+7*p+5*(i-3*r-p)

private theorem fiveSevenWalk (hr : 3*r+p ≤ k) (hs : 9*r+7*p+5*(k-3*r-p) = N)
    (hd : 14 ≤ N) : OnPair N k 5 7 := by
  have shape (i : Nat) : fiveSevenVertex r p i =
      if i < 3*r then (if i%3 = 1 then 3*i+4 else if i%3 = 2 then 3*i-4 else 3*i)
      else if i < 3*r+p then 9*r+7*(i-3*r) else 9*r+7*p+5*(i-3*r-p) := by
    unfold fiveSevenVertex
    split
    · split <;> try omega
      split <;> omega
    · rfl
  have vk : fiveSevenVertex r p k = N := by
    rw [fiveSevenVertex, ite_eq_right (by omega), ite_eq_right (by omega), hs]
  have bound (i : Nat) (hi : i < k) : fiveSevenVertex r p i < N := by
    rw [shape]
    by_cases h : i < 3*r
    · rw [ite_eq_left h]
      split <;> try omega
      split <;> omega
    · rw [ite_eq_right h]
      split <;> omega
  have v0 : fiveSevenVertex r p 0 = 0 := by
    rw [shape]
    split
    · rfl
    · split <;> omega
  apply windingWalk (N := N) v0 vk bound _ _ (by omega) hd
  · intro i j e
    apply Fin.ext
    change fiveSevenVertex r p i.val = fiveSevenVertex r p j.val at e
    rw [shape, shape] at e
    by_cases hi : i.val < 3*r <;> by_cases hj : j.val < 3*r <;>
      by_cases hi' : i.val < 3*r+p <;> by_cases hj' : j.val < 3*r+p <;>
      simp only [hi,hj,hi',hj',ite_true,ite_false] at e <;>
      (repeat' split at e) <;> omega
  · intro i _
    rw [shape, shape]
    by_cases hi : i < 3*r <;> by_cases hj : i+1 < 3*r <;>
      by_cases hi' : i < 3*r+p <;> by_cases hj' : i+1 < 3*r+p <;>
      simp only [hi,hj,hi',hj',ite_true,ite_false] <;>
      (repeat' split) <;> unfold gap <;> omega

private theorem pair12 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 1 2 := by
  have h := twoDistances 1 2 ((k-1)/2) (4*k-3) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [show 2*((k-1)/2)+2-1 = k by omega] at h
  exact h

private theorem pair25 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 2 5 := by
  have h := parityPair (b := 5) (r := (k-7)/2) (N := 4*k-3) (by decide) (by decide) (by omega) (by omega)
  rwa [show 5+2*((k-7)/2)+2 = k by omega] at h

private theorem pair27 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 2 7 := by
  have h := parityPair (b := 7) (r := (k-9)/2) (N := 4*k-3) (by decide) (by decide) (by omega) (by omega)
  rwa [show 7+2*((k-9)/2)+2 = k by omega] at h

private theorem pair17 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 1 7 :=
  monotonePair (r := (k-1)/2) (by decide) (by omega) (by omega) (by omega)

private theorem pair15 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 1 5 := by
  by_cases h : k%4 = 1
  · exact monotonePair (r := (3*k-3)/4) (by decide) (by omega) (by omega) (by omega)
  · exact oneFiveBend (r := (3*k-5)/4) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem pair57 (hk : k%2 = 1) (hl : 9 ≤ k) : OnPair (4*k-3) k 5 7 := by
  let t := (k-9)/6
  have ht : k = 6*t+9 ∨ k = 6*t+11 ∨ k = 6*t+13 := by dsimp [t]; omega
  rcases ht with h | h | h
  · exact fiveSevenWalk (r := t+2) (p := 0) (by omega) (by omega) (by omega)
  · exact fiveSevenWalk (r := t+3) (p := 2) (by omega) (by omega) (by omega)
  · exact fiveSevenWalk (r := t+3) (p := 1) (by omega) (by omega) (by omega)

/-- Multiplication by two on the vertex residues. -/
def doubleVertex (u : Fin N) : Fin N :=
  ⟨2*u.val % N, Nat.mod_lt _ (by have := u.isLt; omega)⟩

private theorem reduceDouble (u : Fin N) :
    (doubleVertex u).val = if 2*u.val < N then 2*u.val else 2*u.val-N := by
  have hu := u.isLt
  change (2*u.val)%N = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def halfVertex (ho : N%2 = 1) (v : Fin N) : Fin N :=
  ⟨if v.val%2 = 0 then v.val/2 else (v.val+N)/2, by
    have := v.isLt
    split <;> omega⟩

private theorem double_half (ho : N%2 = 1) (v : Fin N) : doubleVertex (halfVertex ho v) = v := by
  apply Fin.ext
  have := v.isLt
  rw [reduceDouble]
  simp only [halfVertex, Fin.val_mk]
  by_cases h : v.val%2 = 0 <;> simp only [h, ite_true, ite_false] <;> split <;> omega

theorem doubleVertex_injective (ho : N%2 = 1) : Injective (doubleVertex (N := N)) := by
  intro u v h
  apply Fin.ext
  have hu := u.isLt
  have hv := v.isLt
  have e := congrArg Fin.val h
  rw [reduceDouble, reduceDouble] at e
  by_cases a : 2*u.val < N <;> by_cases b : 2*v.val < N <;>
    simp only [a,b,ite_true,ite_false] at e <;> omega

def doubleDistance (N d : Nat) : Nat := min (2*d) (N-2*d)

theorem doubleVertex_distance (u v : Fin N) :
    distance (doubleVertex u) (doubleVertex v) = doubleDistance N (distance u v) := by
  have hu := u.isLt
  have hv := v.isLt
  unfold distance doubleDistance gap
  rw [reduceDouble, reduceDouble]
  by_cases a : 2*u.val < N <;> by_cases b : 2*v.val < N <;>
    simp only [a,b,ite_true,ite_false] <;> omega

private theorem doubleDistance_injective (ho : N%2 = 1) (ha : 2*a ≤ N) (hb : 2*b ≤ N)
    (e : doubleDistance N a = doubleDistance N b) : a = b := by
  unfold doubleDistance at e
  omega

private theorem liftPair (ho : N%2 = 1) (ha : 2*a ≤ N) (hb : 2*b ≤ N)
    (h : OnPair N k (doubleDistance N a) (doubleDistance N b)) : OnPair N k a b := by
  obtain ⟨z, hz⟩ := h
  let w : Cycle N k := ⟨fun i => halfVertex ho (z.vertex i), fun i j e =>
    z.simple (by simpa only [double_half] using congrArg doubleVertex e)⟩
  refine ⟨w, fun i => ?_⟩
  have he := doubleVertex_distance (w.vertex i) (w.vertex (next i))
  change distance (doubleVertex (halfVertex ho (z.vertex i)))
    (doubleVertex (halfVertex ho (z.vertex (next i)))) = _ at he
  rw [double_half, double_half] at he
  have hd := distance_bound (w.vertex i) (w.vertex (next i))
  rcases hz i with h | h
  · exact Or.inl (doubleDistance_injective ho hd ha (he.symm.trans h))
  · exact Or.inr (doubleDistance_injective ho hd hb (he.symm.trans h))

def conflictDistances (i : Fin 4) : Nat :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 5 else 7

def autoDistances (k : Nat) (i : Fin 4) : Nat :=
  if i = 0 then 2*k-2 else if i = 1 then 1 else if i = 2 then 2*k-4 else 2*k-5

private theorem cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem autoDistances_double (hl : 9 ≤ k) (i : Fin 4) :
    doubleDistance (4*k-3) (autoDistances k i) = conflictDistances i := by
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    simp [autoDistances, conflictDistances, doubleDistance] <;> omega

/-- Any two of the four listed distances support a simple k-cycle. -/
def ConflictCore (N k : Nat) (s : Fin 4 → Nat) : Prop :=
  ∀ i j, i.val < j.val →
    ∃ z : Cycle N k, ∀ t, distance (z.vertex t) (z.vertex (next t)) = s i ∨
      distance (z.vertex t) (z.vertex (next t)) = s j

theorem smallDistance_conflictCore (hk : k%2 = 1) (hl : 9 ≤ k) :
    ConflictCore (4*k-3) k conflictDistances := by
  intro i j hij
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    rcases cases4 j with rfl | rfl | rfl | rfl <;>
    first | (exfalso; exact (by decide : ¬ _) hij)
          | exact pair12 hk hl | exact pair15 hk hl | exact pair17 hk hl
          | exact pair25 hk hl | exact pair27 hk hl | exact pair57 hk hl

theorem auto_conflictCore (hk : k%2 = 1) (hl : 9 ≤ k) :
    ConflictCore (4*k-3) k (autoDistances k) := by
  intro i j hij
  have hd (i : Fin 4) : 2*autoDistances k i ≤ 4*k-3 := by
    rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [autoDistances] <;> omega
  apply liftPair (by omega) (hd i) (hd j)
  rw [autoDistances_double hl, autoDistances_double hl]
  exact smallDistance_conflictCore hk hl i j hij

theorem autoCore_threeColor (hk : k%2 = 1) (hl : 9 ≤ k) (p : Nat → Fin 3) :
    Contains (coloring (N := 4*k-3) p) k := by
  obtain ⟨i,j,hij,e⟩ := pigeonhole (fun i => p (autoDistances k i))
  obtain ⟨z,hz⟩ := auto_conflictCore hk hl i j hij
  exact contains_of_distances p _ _ z hz e

end CirculantRamsey
