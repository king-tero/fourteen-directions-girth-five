import Mathlib

/-! Additive labels and the fourteen projective directions. -/

namespace GirFive

structure Labels (F K : Type) [Field F] [Field K] [CharP K 13] where
  label : F →+ K
  factor : Fin 14 → F
  dir : Fin 14 → K
  fac_ne : ∀ i, factor i ≠ 0
  dir_ne : ∀ i, dir i ≠ 0
  equivariant : ∀ i x, label (factor i * x) = dir i * label x
  disjoint : ∀ {i j : Fin 14} {a b : ℕ}, 1 ≤ a → a ≤ 12 → 1 ≤ b → b ≤ 12 →
    dir i * (a : K) = dir j * (b : K) → i = j
  uniform : ∀ c, Nat.card {x : F // label x = c} * 169 = Nat.card F

end GirFive
