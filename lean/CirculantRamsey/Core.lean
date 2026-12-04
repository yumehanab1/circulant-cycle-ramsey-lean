import Std

namespace CirculantRamsey

abbrev Injective (f : α → β) := ∀ ⦃i j⦄, f i = f j → i = j

abbrev Coloring (N q : Nat) := Fin N → Fin N → Fin q

def next {k : Nat} (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem next_val (i : Fin k) : (next i).val = if i.val+1 < k then i.val+1 else 0 := by
  have hi := i.isLt
  change (i.val+1)%k = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val+1 = k by omega, Nat.mod_self]

theorem fin_injective_le {f : Fin k → Fin m} (hf : Injective f) : k ≤ m := by
  have hn : ((List.finRange k).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange k).imp (fun h e => h (hf e))
  simpa using hn.length_le_of_subset (l₂ := List.finRange m) (fun a _ => List.mem_finRange a)

structure Cycle (N k : Nat) where
  vertex : Fin k → Fin N
  simple : Injective vertex

def Copy (c : Coloring N q) (z : Cycle N k) (color : Fin q) : Prop :=
  ∀ i, c (z.vertex i) (z.vertex (next i)) = color

def Contains (c : Coloring N q) (k : Nat) : Prop := ∃ (z : Cycle N k) (color : Fin q), Copy c z color

def Avoids (c : Coloring N q) (k : Nat) : Prop := ¬ Contains c k

namespace Circulant

def gap (x y : Nat) : Nat := (x - y) + (y - x)
def distance (u v : Fin N) : Nat := min (gap u.val v.val) (N - gap u.val v.val)
def coloring (p : Nat → Fin q) : Coloring N q := fun u v => p (distance u v)

theorem distance_symm (u v : Fin N) : distance u v = distance v u := by
  simp [distance, gap, Nat.add_comm]

theorem distance_of_gap (u v : Fin N) (h : gap u.val v.val = d) (hd : 2*d ≤ N) :
    distance u v = d := by
  simp [distance, h, Nat.min_eq_left (show d ≤ N-d by omega)]

theorem distance_of_wrap (u v : Fin N) (h : gap u.val v.val = N-d) (hd : 2*d ≤ N) :
    distance u v = d := by
  unfold distance
  rw [h, Nat.min_eq_right] <;> omega

theorem distance_pos {u v : Fin N} (h : u ≠ v) : 0 < distance u v := by
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.val ≠ v.val := fun e => h (Fin.ext e)
  unfold distance gap
  omega

theorem distance_bound (u v : Fin N) : 2 * distance u v ≤ N := by
  unfold distance
  omega

def ofNat (v : Fin k → Nat) (bound : ∀ i, v i < N) (inj : Injective v) : Cycle N k where
  vertex i := ⟨v i, bound i⟩
  simple := fun _ _ h => inj (congrArg Fin.val h)

theorem contains_of_distances (p : Nat → Fin q) (a b : Nat) (z : Cycle N k)
    (h : ∀ i, distance (z.vertex i) (z.vertex (next i)) = a ∨
      distance (z.vertex i) (z.vertex (next i)) = b) (hc : p a = p b) :
    Contains (coloring (N := N) p) k := by
  refine ⟨z, p a, fun i => ?_⟩
  rcases h i with e | e <;> simp [coloring, e, hc]

theorem pigeonhole (f : Fin (q+1) → Fin q) :
    ∃ i j : Fin (q+1), i.val < j.val ∧ f i = f j := by
  classical
  induction q with
  | zero => exact Fin.elim0 (f 0)
  | succ q ih =>
    let tail : Fin (q+2) := Fin.last (q+1)
    let c := f tail
    by_cases h : ∃ i : Fin (q+1), f i.castSucc = c
    · obtain ⟨i, hi⟩ := h
      exact ⟨i.castSucc, tail, i.isLt, hi⟩
    · let g (i : Fin (q+1)) : Fin q :=
        ⟨if (f i.castSucc).val < c.val then (f i.castSucc).val else (f i.castSucc).val - 1, by
          have hne : (f i.castSucc).val ≠ c.val := fun e => h ⟨i, Fin.ext e⟩
          have h1 := (f i.castSucc).isLt
          have h2 := c.isLt
          split <;> omega⟩
      obtain ⟨i, j, hij, e⟩ := ih g
      have hv := congrArg Fin.val e
      change (if (f i.castSucc).val < c.val then (f i.castSucc).val else (f i.castSucc).val - 1) =
        (if (f j.castSucc).val < c.val then (f j.castSucc).val else (f j.castSucc).val - 1) at hv
      have hi : (f i.castSucc).val ≠ c.val := fun e => h ⟨i, Fin.ext e⟩
      have hj : (f j.castSucc).val ≠ c.val := fun e => h ⟨j, Fin.ext e⟩
      exact ⟨i.castSucc, j.castSucc, hij, Fin.ext (by split at hv <;> split at hv <;> omega)⟩

end Circulant
end CirculantRamsey
