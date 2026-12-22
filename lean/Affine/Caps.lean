import Affine.Sums

namespace GirFive

open Finset
open scoped Pointwise

/-- Four elementary numerical upper bounds for the pair count. -/
def gcap (l u : ℕ) : ℕ := min l u * (2 * u + 1 - min l u)

def cap (p d j : ℕ) : ℕ :=
  let l := p / 2 - j
  let h := p - 1 - d
  let loss₁ := (2 * l - d) ^ 2 / 4
  let loss₂ := (gcap l (h - j) + gcap l j) / 2 - h * (2 * j)
  let b := l ^ 2 - max loss₁ loss₂
  if d ≤ l + 1 then min b (d * (d - 1) / 2) else b

/-- Squared edge ratio, with denominators cleared. -/
def Within (p Q d E : ℕ) : Prop :=
  6018307841 * 8 * ((p-1) * Q * (Q-d) + (Q-1)*E)^2 ≤
    6032412800 * (p-1)^2 * Q * (2*Q-d)^3

variable {p : ℕ} [Fact p.Prime]

/-- In a saturated direction, every usable sign is assigned. -/
structure Full (A B D : Finset (ZMod p)) : Prop where
  zero : 0 ∉ D
  left : A ⊆ D
  right : B ⊆ D
  apart : Disjoint A (-B)
  cover : A ∪ (-B) = D ∪ (-D)
  order : #A ≤ #B

end GirFive
