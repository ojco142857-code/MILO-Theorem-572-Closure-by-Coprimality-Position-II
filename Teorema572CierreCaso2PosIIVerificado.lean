import Teorema572CierreCaso2PosII

/-
  Teorema #572 de MILO — Objetivo Lake verificado con motores estructurales
  Módulo de verificación: Teorema572CierreCaso2PosIIVerificado
  Sin sorry, sin sorryAx, sin native_decide; exclusivamente axiomas estándar.
-/

namespace MILO.Teorema572

open CuadradosMagicos3x3.Nivel3

/-- Identidades polinómicas exactas del medio ángulo en Posición II `(-1,-1,-1)` de `c = 1`. -/
theorem identidades_medio_angulo_posII_mmm_c1 (R I uq vq ur vr : Int) :
    let Q := uq ^ 2 + vq ^ 2
    let W := ur ^ 2 + vr ^ 2
    let S := uq ^ 2 - vq ^ 2
    let J := 2 * uq * vq
    let T := ur ^ 2 - vr ^ 2
    let K := 2 * ur * vr
    let Ap := uq * ur - vq * vr
    let Bp := uq * vr + vq * ur
    let Am := uq * ur + vq * vr
    let Bm := vq * ur - uq * vr
    let Xp := R * Ap + I * Bp
    let Yp := I * Ap - R * Bp
    Ap ^ 2 + Bp ^ 2 = Q * W ∧
    Xp ^ 2 + Yp ^ 2 = (R ^ 2 + I ^ 2) * Q * W ∧
    J * T - S * K = 2 * Am * Bm ∧
    Q * (I * T - R * K) = Yp * Am + Xp * Bm ∧
    W * (I * S - R * J) = Yp * Am - Xp * Bm := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Puente algebraico del Caso 2: de `Xp^2 + Yp^2 = P^2 * Q * W` y `Yp^2 = 4 * P^2 * Bm^2`
    resulta inmediatamente `P^2 | Xp^2`. -/
theorem divisibilidad_P2_Xp2_posII_mmm_c1 (Xp Yp P Q W Bm : Int)
    (hnorm : Xp ^ 2 + Yp ^ 2 = P ^ 2 * Q * W)
    (hYp : Yp ^ 2 = 4 * P ^ 2 * Bm ^ 2) :
    P ^ 2 ∣ Xp ^ 2 :=
  ⟨Q * W - 4 * Bm ^ 2, by grind⟩

/-- Cierre completo del Caso 2 directamente desde la ecuación de norma y la coprimalidad. -/
theorem cierre_completo_caso2_desde_norma (Xp Yp P Q W Bm D0 : Int)
    (hP_gt1 : 1 < P)
    (hnorm : Xp ^ 2 + Yp ^ 2 = P ^ 2 * Q * W)
    (hYp : Yp ^ 2 = 4 * P ^ 2 * Bm ^ 2)
    (hD0 : D0 = Xp * Bm ∨ D0 = -(Xp * Bm))
    (hcop : Coprimos P D0) : False :=
  cierre_caso2_coprimalidad_posII_mmm_c1 P Xp Bm D0 hP_gt1
    (divisibilidad_P2_Xp2_posII_mmm_c1 Xp Yp P Q W Bm hnorm hYp) hD0 hcop

private theorem odd_mul (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

private theorem even_mul_left (a b : Int) (ha : a % 2 = 0) : (a * b) % 2 = 0 := by
  rw [Int.mul_emod, ha, Int.zero_mul]; decide

/-- Cierre complementario del Caso 1 (paridad): `Xp` es impar frente a `± 2 * P * Am` par. -/
theorem cierre_caso1_paridad_posII_mmm_c1
    (R I uq vq ur vr P Am : Int)
    (hR : R % 2 = 1) (hI : I % 2 = 0)
    (huq : uq % 2 = 1) (hvq : vq % 2 = 0)
    (hur : ur % 2 = 1) (_hvr : vr % 2 = 0)
    (heq : R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur) = 2 * P * Am ∨
           R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur) = -(2 * P * Am)) :
    False := by
  have h1 : (uq * ur) % 2 = 1 := odd_mul uq ur huq hur
  have h2 : (vq * vr) % 2 = 0 := even_mul_left vq vr hvq
  have hAp : (uq * ur - vq * vr) % 2 = 1 := by omega
  have hRAp : (R * (uq * ur - vq * vr)) % 2 = 1 := odd_mul R _ hR hAp
  have hIBp : (I * (uq * vr + vq * ur)) % 2 = 0 := even_mul_left I _ hI
  have hXp : (R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur)) % 2 = 1 := by omega
  rcases heq with h | h
  · rw [h, Int.mul_assoc 2 P Am] at hXp; omega
  · have hneg : -(2 * P * Am) = 2 * (-(P * Am)) := by grind
    rw [h, hneg] at hXp; omega

/-- Testigos de necesidad estricta de las dos hipótesis del Teorema #572:
    (1) sin `1 < P`: `P = 1, Xp = 3, Bm = 1, D0 = 3` satisface todas las demás hipótesis;
    (2) sin `Coprimos P D0`: `P = 5, Xp = 5, Bm = 1, D0 = 5` satisface todas las demás hipótesis. -/
theorem necesidad_hipotesis_572 :
    ((1 : Int) ^ 2 ∣ 3 ^ 2 ∧ (3 : Int) = 3 * 1 ∧ Coprimos 1 3) ∧
    ((1 : Int) < 5 ∧ (5 : Int) ^ 2 ∣ 5 ^ 2 ∧ (5 : Int) = 5 * 1) := by
  refine ⟨⟨⟨9, by decide⟩, by decide, ⟨1, 0, by decide⟩⟩,
          ⟨by decide, ⟨1, by decide⟩, by decide⟩⟩

/-- Teorema Maestro del paquete #572: cierra simultáneamente Caso 1 y Caso 2 de
    Posición II `(-1,-1,-1)` en el régimen triplemente central de `c = 1`. -/
theorem teorema_maestro_572
    (R I uq vq ur vr P Am Bm D0 : Int)
    (hP_gt1 : 1 < P) (hRI : R ^ 2 + I ^ 2 = P ^ 2)
    (hR : R % 2 = 1) (hI : I % 2 = 0)
    (huq : uq % 2 = 1) (hvq : vq % 2 = 0)
    (hur : ur % 2 = 1) (hvr : vr % 2 = 0)
    (hcop : Coprimos P D0)
    (hcasos :
      (R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur) = 2 * P * Am ∨
       R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur) = -(2 * P * Am)) ∨
      ((D0 = (R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur)) * Bm ∨
        D0 = -((R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur)) * Bm)) ∧
       (I * (uq * ur - vq * vr) - R * (uq * vr + vq * ur)) ^ 2 = 4 * P ^ 2 * Bm ^ 2)) :
    False := by
  rcases hcasos with h1 | ⟨hD0, hYp⟩
  · exact cierre_caso1_paridad_posII_mmm_c1 R I uq vq ur vr P Am hR hI huq hvq hur hvr h1
  · have hid := (identidades_medio_angulo_posII_mmm_c1 R I uq vq ur vr).2.1
    rw [hRI] at hid
    exact cierre_completo_caso2_desde_norma
      (R * (uq * ur - vq * vr) + I * (uq * vr + vq * ur))
      (I * (uq * ur - vq * vr) - R * (uq * vr + vq * ur))
      P (uq ^ 2 + vq ^ 2) (ur ^ 2 + vr ^ 2) Bm D0 hP_gt1 hid hYp hD0 hcop

#print axioms cierre_caso2_coprimalidad_posII_mmm_c1
#print axioms identidades_medio_angulo_posII_mmm_c1
#print axioms divisibilidad_P2_Xp2_posII_mmm_c1
#print axioms cierre_completo_caso2_desde_norma
#print axioms cierre_caso1_paridad_posII_mmm_c1
#print axioms necesidad_hipotesis_572
#print axioms teorema_maestro_572

end MILO.Teorema572
