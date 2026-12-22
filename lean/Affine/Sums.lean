import Mathlib

namespace GirFive

open Finset

variable {p : ℕ}

/-- The number of ordered representations of a residue as a sum. -/
def reps (A B : Finset (ZMod p)) (x : ZMod p) : ℕ :=
  #{y ∈ A | x - y ∈ B}

/-- Eligible ordered pairs of reciprocal labels in one direction. -/
def joint (A B D : Finset (ZMod p)) : ℕ :=
  ∑ x ∈ D, reps A B x

/-- Pollard's inequality over the prime field. -/
def PollardAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A B : Finset (ZMod p)) (t : ℕ), t ≤ #A → t ≤ #B →
    t * min p (#A + #B - t) ≤ ∑ x : ZMod p, min t (reps A B x)

end GirFive
