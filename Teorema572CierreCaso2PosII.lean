/-
  Teorema #572 de MILO — Extracto puro verificado en Lean 4.36.0
  Fuente en el repositorio MILO:
    FORMAL_N3/AuditoriaSeccion8_7.lean (líneas 67–91, Sección 8.7)
  Autor del proyecto MILO: Guillermo Antonio Rojas Avilés (Honda, Tolima, Colombia)
-/

namespace CuadradosMagicos3x3.Nivel3

/-- Coprimalidad de Bézout en `ℤ` (equivalente exacto de `IsCoprime` en `ℤ`). -/
def Coprimos (x y : Int) : Prop := ∃ a b : Int, a * x + b * y = 1

/-- Teorema #572 de MILO: cierre incondicional del Caso 2 de Posición II `(-1,-1,-1)`
    en el régimen triplemente central de `c = 1` (Nivel 3). De `P^2 | Xp^2` con
    `D0 = ± Xp * Bm` resulta `P | D0^2`, contradiciendo `gcd(P, D0) = 1` con `1 < P`. -/
theorem cierre_caso2_coprimalidad_posII_mmm_c1
    (P Xp Bm D0 : Int)
    (hP_gt1 : 1 < P)
    (hP2_Xp2 : P ^ 2 ∣ Xp ^ 2)
    (hD0 : D0 = Xp * Bm ∨ D0 = -(Xp * Bm))
    (hcop : Coprimos P D0) : False := by
  rcases hP2_Xp2 with ⟨k, hk⟩
  have hP_D02 : P ∣ D0 ^ 2 := by
    refine ⟨P * k * Bm ^ 2, ?_⟩
    rcases hD0 with rfl | rfl <;> grind
  rcases hcop with ⟨a, b, hab⟩
  rcases hP_D02 with ⟨q, hq⟩
  have hP_dvd1 : P ∣ 1 := by
    refine ⟨a * a * P + 2 * a * b * D0 + b * b * q, ?_⟩
    have hsq : (a * P + b * D0) ^ 2 = 1 := by rw [hab]; decide
    grind
  rcases hP_dvd1 with ⟨m, hm⟩
  have hm0 : m ≤ 0 ∨ 1 ≤ m := by omega
  rcases hm0 with hm0 | hm1
  · have hmul : P * m ≤ P * 0 := Int.mul_le_mul_of_nonneg_left hm0 (by omega)
    omega
  · have hmul : P * 1 ≤ P * m := Int.mul_le_mul_of_nonneg_left hm1 (by omega)
    omega

#print axioms cierre_caso2_coprimalidad_posII_mmm_c1

end CuadradosMagicos3x3.Nivel3
