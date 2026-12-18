module

public import BKT318

public section

namespace BKT

/-- Bodirsky, Kummer and Thom, JEMS 28 (2026), Corollary 3.18, p. 2246.
For n ≥ 5, the cone of real symmetric copositive matrices has no
spectrahedral lift and no positive first-order definition using
spectrahedra, equality and disequality. -/
theorem corollary_3_18 (n : ℕ) (hn : 5 ≤ n) :
    ¬ IsSpectrahedralShadow (copositiveCone n) ∧
    ¬ PositivelyDefinable (copositiveCone n) := by
  have h := Tower.obstruction n hn
  exact ⟨fun hs ↦ h hs.positive, h⟩

end BKT
