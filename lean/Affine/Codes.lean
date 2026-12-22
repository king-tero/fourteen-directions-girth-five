import Affine.Labels

/-! The thirty ordered pairs of labels and the matched leaf columns. -/

namespace GirFive.Labels

variable {F K : Type} [Field F] [Field K] [CharP K 13] (L : Labels F K)

abbrev Allowed := {ij : Fin 6 × Fin 6 // ij.1.val + ij.2.val ≤ 7}

def valK (n : ℕ) : K := (↑(n + 1) : K)

def roots : Set F := {a | ¬ ∃ i : Fin 9, L.label (a⁻¹) = valK i.val}

abbrev fibre (t : K) := {u : F // L.label u = t}

abbrev Code :=
  (Fin 14) × (Σ ij : Allowed,
      L.fibre (valK ij.val.1.val) × L.fibre (valK ij.val.2.val))

def encode (x : L.Code) : F × F :=
  ((L.factor x.1 * x.2.2.1.val)⁻¹, -(L.factor x.1 * x.2.2.2.val)⁻¹)

def arcs : Set (F × F) := Set.range L.encode

end GirFive.Labels
