import N1155AlgebraicSeed
import N1155RootEnclosures
import N235PrimitiveRealVertex

namespace N1155
open N235 (point_ext cpow_norm sm sm_norm)
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind
open Lean.Grind.OrderedRing
open IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem steer_is_scaled (K t : R) (hk : 0<K) :
    steer K t = (imaged K t).scalePow ((den K t)⁻¹) := by
  have hd := den_positive (t:=t) hk
  apply point_ext
  · change sxNum K t / den K t = (den K t)⁻¹ * (imaged K t).x
    simp [Field.div_eq_mul_inv,N106.imaged,sxNum]
    grind
  · change syNum K t / den K t = (den K t)⁻¹ * (imaged K t).y
    simp [Field.div_eq_mul_inv,N106.imaged,syNum]
    grind

theorem steer_unit (K t : R) (hk : 0<K) :
    (steer K t).normSq = 1 := by
  rw [steer_is_scaled K t hk]
  have hd := den_positive (t:=t) hk
  have hi := Field.inv_mul_cancel (a:=den K t) (by grind : den K t ≠ 0)
  have mm : (imaged K t).normSq = den K t * den K t := by
    grind [N106.imaged,Point.normSq,den]
  change (sm ((den K t)⁻¹) (imaged K t)).normSq=1
  rw [sm_norm,mm]
  grind

theorem neutral_at_1155 (t : R) (lo : (lowerT:R)≤t) (hi : t≤(upperT:R))
    (h : ((imaged (denomT:R) t).cpow 1155).y=0) :
    (steer (denomT:R) t).cpow 1155 = Point.one := by
  let K : R := (denomT:R)
  let a := steer K t
  have hk : 0<K := pos_intCast_of_pos _ (by decide)
  have hv : (a.cpow 1155).y=0 := by
    unfold a
    rw [steer_is_scaled K t hk,Point.cpow_scalePow]
    have h' : ((imaged K t).cpow 1155).y=0 := h
    simp [Point.scalePow,h']
    grind
  have hu := cpow_norm a 1155
  rw [steer_unit K t hk] at hu
  have he : ((a.cpow 1155).x)*((a.cpow 1155).x)=1 := by
    unfold Point.normSq at hu
    rw [hv,Semiring.one_pow] at hu
    grind
  have hs : Covers seedBox (a.scalePow (seedScale:R)) := seedBox_from_parameter t lo hi
  have b := (rootHighFromSeed a hs 1155 (by decide)).1.1
  have bl : 0<((highTable 1155).x.lo:R) := pos_intCast_of_pos _ lastPositive
  have s0 : 0<(seedScale:R) := pos_intCast_of_pos _ (by decide)
  change ((highTable 1155).x.lo:R)≤(seedScale:R)*(a.cpow 1155).x at b
  have xp : 0<(a.cpow 1155).x := by
    by_cases hp : 0<(a.cpow 1155).x
    · exact hp
    · have s := mul_nonneg (show 0≤(seedScale:R) by grind) (show 0≤ -(a.cpow 1155).x by grind)
      grind
  have xe : (a.cpow 1155).x=1 := by
    have zh : (a.cpow 1155).x+1≠0 := by grind
    have hi := Field.mul_inv_cancel (a:=(a.cpow 1155).x+1) zh
    grind
  exact point_ext _ _ xe hv

theorem primitive_order (t : R) (hlo : (lowerT:R)≤t) (hhi : t≤(upperT:R))
    (k : Nat) (h₁ : 0<k) (h₂ : k<1155) :
    (steer (denomT:R) t).cpow k ≠ Point.one := by
  let z := steer (denomT:R) t
  have hs : Covers seedBox (z.scalePow (seedScale:R)) := seedBox_from_parameter t hlo hhi
  have hx := (rootHighFromSeed z hs k (by omega)).1.2
  have hh := noEarlyOne k h₁ h₂
  have hh' : 0<((seedScale-(highTable k).x.hi : Int):R) := pos_intCast_of_pos (seedScale-(highTable k).x.hi) (by omega)
  rw [Ring.intCast_sub] at hh'
  intro he
  change z.cpow k=Point.one at he
  rw [he] at hx
  change (seedScale:R)*(1:R)≤((highTable k).x.hi:R) at hx
  grind

theorem primitive_regular_witness :
    ∃ t : R, (lowerT:R)≤t ∧ t≤(upperT:R) ∧
      let a := steer (denomT:R) t
      a.normSq=1 ∧ a.cpow 1155=Point.one ∧ ∀ k, 0<k → k<1155 → a.cpow k≠Point.one := by
  obtain ⟨t,l,u,e⟩ := realSeedParameter
  exact ⟨t,l,u,steer_unit _ _ (pos_intCast_of_pos _ (by decide)),
    neutral_at_1155 t l u e,primitive_order t l u⟩

#print axioms primitive_regular_witness
end N1155
