import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4407

def coef (p : Fin 3 → Bool) : ZMod 4 :=
  if p = ![true, true, false] then 1
  else if p = ![false, true, false] then -1
  else if p = ![false, false, false] then 1 else 0

end PEqualNP.Outside.L_lib_4407

theorem PEqualNP.Outside.L_lib_4407 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  have hx := congrArg (fun s : Finset (Fin 3 → Bool) => (![true, false, false] : Fin 3 → Bool) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hin : ∃ c : (Fin 3 → Bool) → ZMod 4,
      (∑ p ∈ Finset.univ.filter (fun p : Fin 3 → Bool => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧
      ∀ i, (∑ p ∈ Finset.univ.filter (fun p : Fin 3 → Bool => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i then 1 else 0)) = (if (![true, false, false] : Fin 3 → Bool) i then 1 else 0) :=
    ⟨PEqualNP.Outside.L_lib_4407.coef, by decide, by decide⟩
  have hnot : ¬ (((∑ i : Fin 3, if (![true, false, false] : Fin 3 → Bool) i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1)) := by decide
  exact hnot (hx.mpr hin)
