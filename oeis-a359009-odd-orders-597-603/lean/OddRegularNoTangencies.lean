import OddTangencyParityObstruction
import OddTangencyConjugatePairs

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local infixl:70 " *ₚ " => turn

theorem tangentGap_turn (u : Point R) (hu : u.normSq=1) (a b : Carrier) :
    tangencyGap (a.turn u) (b.turn u)=tangencyGap a b := by
  unfold tangencyGap
  change (let q := a.rsq+b.rsq-((turn u a.center).sub (turn u b.center)).normSq
    4*a.rsq*b.rsq-q*q)=_
  rw [←turn_distrib_sub,norm_turn_unit _ _ hu]

theorem normalized_conjugate_second (r a b : Point R)
    (hr : r.normSq=1) (ha : a.normSq=1)
    (p : (r *ₚ r) *ₚ (a *ₚ b)=𝟙) :
    r *ₚ b=conj (r *ₚ a) := by
  have e : (r *ₚ a) *ₚ (r *ₚ b)=(r *ₚ r) *ₚ (a *ₚ b) := by
    apply point_ext_rc <;> grind [turn,Point.cmul]
  have ar : (r *ₚ a).normSq=1 := (norm_turn_unit _ _ hr).trans ha
  apply turn_injective (r *ₚ a) ar
  rw [e,p,rootTurn_comm (r *ₚ a) _,turn_conj_unit _ ar]

theorem normalized_product_one (u p : Point R) (hu : u.normSq=1) (h : u *ₚ u=p) :
    (conj u *ₚ conj u) *ₚ p=𝟙 := by
  have e := turn_conj_unit u hu
  rw [←h]
  apply point_ext_rc <;> grind [turn,Point.cmul,conj,Point.one,Point.normSq]

theorem Polygon.chord_no_tangency {n} (P : Polygon n) (odd : n%2=1)
    (i j k l : Fin n) (ij : i≠j) (kl : k≠l)
    (nd : P.chord i j ij≠P.chord k l kl)
    (p : Point R) (ap : (P.chord i j ij).has p) (bp : (P.chord k l kl).has p) :
    tangencyDet (p.sub (P.chord i j ij).center) (p.sub (P.chord k l kl).center)≠0 := by
  let A := P.chord i j ij
  let B := P.chord k l kl
  intro tangent
  have gap := (tangency_at_intersection_iff_gap_zero A B p ap bp).mp tangent
  have same := P.tangency_same_product odd i j k l ij kl gap
  obtain ⟨o,oe⟩ := P.odd_square_root_vertex odd (shifted i j)
  rw [P.shift_vert] at oe
  let r := conj (P.vert o)
  let v := oddUnshift o ⟨0,Nat.zero_lt_of_lt o.isLt⟩
  have vr : P.vert v=r := (P.conj_vert o).symm
  have ru : r.normSq=1 := (conj_norm _).trans (P.vert_unit o)
  have hA := normalized_product_one _ _ (P.vert_unit o) oe
  have hB : (r *ₚ r) *ₚ (P.vert k *ₚ P.vert l)=𝟙 := by rw [←same];exact hA
  have eA := normalized_conjugate_second r (P.vert i) (P.vert j) ru (P.vert_unit i) hA
  have eB := normalized_conjugate_second r (P.vert k) (P.vert l) ru (P.vert_unit k) hB
  let I := shifted v i
  let J := shifted v k
  have uI : P.vert I=r *ₚ P.vert i := by unfold I;rw [P.shift_vert,vr]
  have uJ : P.vert J=r *ₚ P.vert k := by unfold J;rw [P.shift_vert,vr]
  have ni : P.vert I≠conj (P.vert I) := by
    rw [uI,←eA]
    intro e
    exact ij (P.vert_injective (turn_injective r ru e))
  have nj : P.vert J≠conj (P.vert J) := by
    rw [uJ,←eB]
    intro e
    exact kl (P.vert_injective (turn_injective r ru e))
  have c₀ (w x : Fin n) (wx : w≠x) (s : Fin n)
      (f : P.vert s=r *ₚ P.vert w)
      (g : r *ₚ P.vert x=conj (r *ₚ P.vert w))
      (h : P.vert s≠conj (P.vert s)) :
      (P.chord w x wx).turn r=diameterCarrier (P.vert s) (conj (P.vert s)) h := by
    change (diameterCarrier (P.vert w) (P.vert x) _).turn r=_
    rw [diameterCarrier_turn r _ _ ru]
    apply Carrier.ext_fields
    · change (r *ₚ P.vert w).add (r *ₚ P.vert x)=(P.vert s).add (conj (P.vert s))
      rw [f,g]
    · change ((r *ₚ P.vert w).sub (r *ₚ P.vert x)).normSq=((P.vert s).sub (conj (P.vert s))).normSq
      rw [f,g]
  have ar := c₀ i j ij I uI eA ni
  have br := c₀ k l kl J uJ eB nj
  have ta : (A.turn r).has (r *ₚ p) := by
    unfold Carrier.has
    rw [turn_comp_power _ ru]
    exact ap
  have tb : (B.turn r).has (r *ₚ p) := by
    unfold Carrier.has
    rw [turn_comp_power _ ru]
    exact bp
  have tg : tangencyGap (A.turn r) (B.turn r)=0 := by rw [tangentGap_turn _ ru];exact gap
  change (A.turn r)=_ at ar
  change (B.turn r)=_ at br
  rw [ar] at ta
  rw [br] at tb
  rw [ar,br] at tg
  have eq := P.conjugate_pair_tangency odd I J ni nj (r *ₚ p) ta tb tg
  apply nd
  apply carrier_turn_injective r ru
  change A.turn r=B.turn r
  rw [ar,br]
  rcases eq with e|e
  · apply Carrier.ext_fields
    · change (P.vert I).add (conj (P.vert I))=(P.vert J).add (conj (P.vert J))
      rw [e]
    · change ((P.vert I).sub (conj (P.vert I))).normSq=((P.vert J).sub (conj (P.vert J))).normSq
      rw [e]
  · rw [diameterCarrier_symm (P.vert J) _ nj]
    have e' : conj (P.vert I)=P.vert J := by
      rw [e,conj_twice]
    apply Carrier.ext_fields
    · change (P.vert I).add (conj (P.vert I))=(conj (P.vert J)).add (P.vert J)
      rw [e',e]
    · change ((P.vert I).sub (conj (P.vert I))).normSq=((conj (P.vert J)).sub (P.vert J)).normSq
      rw [e',e]

theorem Polygon.odd_carriers_transverse {n} (P : Polygon n) (odd : n%2=1)
    (A B : Carrier) (ma : A∈P.carriers) (mb : B∈P.carriers) (nd : A≠B)
    (p : Point R) (ap : A.has p) (bp : B.has p) :
    tangencyDet (p.sub A.center) (p.sub B.center)≠0 := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff A).mp ma
  obtain ⟨k,l,kl,rfl⟩ := (P.carriers_iff B).mp mb
  exact P.chord_no_tangency odd i j k l ij kl nd p ap bp

#print axioms Polygon.odd_carriers_transverse
end A359AllOrder
