import Affine.Caps

namespace GirFive

def StrictWithin (p Q d E : ℕ) : Prop :=
  6018307841 * 8 * ((p-1) * Q * (Q-d) + (Q-1)*E)^2 <
    6032412800 * (p-1)^2 * Q * (2*Q-d)^3

theorem StrictWithin.le {p Q d E : ℕ} (h : StrictWithin p Q d E) :
    Within p Q d E := Nat.le_of_lt h

end GirFive
