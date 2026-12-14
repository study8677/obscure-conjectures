import PhaseStrict1155
import AllOrderDigonPolygon

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

theorem phase_unit_1155 (P : Polygon 1155) (d : Nat) :
    (phaseValue P.gen d).normSq=1 := by
  have q := cpow_unit P.gen P.unit (phaseHighIx d)
  unfold phaseValue
  split
  · exact q
  · simp only [Point.normSq] at q ⊢
    grind only

theorem phase_add_1155 (P : Polygon 1155) (i j : Nat) :
    phaseValue P.gen (i+j)=turn (phaseValue P.gen i) (phaseValue P.gen j) := by
  have F (k : Nat) : P.gen.cpow (phaseHighIx k)=P.gen.cpow (578*k) := P.gen_pow_mod _
  have e : P.gen.cpow (578*(i+j))=turn (P.gen.cpow (578*i)) (P.gen.cpow (578*j)) := by
    rw [Nat.mul_add,turn_pows]
  unfold phaseValue
  simp only [F]
  rw [e]
  by_cases a0 : i%2=0 <;> by_cases b0 : j%2=0
  · have h : (i+j)%2=0 := by omega
    simp only [a0,b0,h,ite_true]
  · have h : (i+j)%2≠0 := by omega
    simp only [a0,b0,h,ite_true,ite_false]
    apply point_ext_rc <;> simp only [turn,Point.cmul] <;> grind only
  · have h : (i+j)%2≠0 := by omega
    simp only [a0,b0,h,ite_true,ite_false]
    apply point_ext_rc <;> simp only [turn,Point.cmul] <;> grind only
  · have h : (i+j)%2=0 := by omega
    simp only [a0,b0,h,ite_true,ite_false]
    apply point_ext_rc <;> simp only [turn,Point.cmul] <;> grind only

theorem phase_even_1155 (P : Polygon 1155) (d : Nat) :
    phaseValue P.gen (2*d)=P.gen.cpow d := by
  unfold phaseValue
  have v : (2*d)%2=0 := by omega
  simp only [v,ite_true]
  change P.gen.cpow ((578*(2*d))%1155)=P.gen.cpow d
  have H : (578*(2*d))%1155=d%1155 := by omega
  rw [H,P.gen_pow_mod]

theorem phase_odd_period_1155 (P : Polygon 1155) :
    phaseValue P.gen 1155=(⟨-1,0⟩ : Point R) := by
  have e : phaseHighIx 1155=0 := by decide
  have f : (1155:Nat)%2≠0 := by decide
  unfold phaseValue
  simp only [e,f,ite_false,Point.cpow,Point.one]
  grind only

theorem phase_period_1155 (P : Polygon 1155) (k : Nat) :
    phaseValue P.gen (2310+k)=phaseValue P.gen k := by
  rw [phase_add_1155]
  have e : phaseValue P.gen 2310=Point.one := (phase_even_1155 P 1155).trans P.period
  rw [e,turn_identity]

theorem centered_sum_phase1155 (P : Polygon 1155) (d : Nat) :
    Point.one.add (P.gen.cpow d)=
      turn (phaseValue P.gen d) (⟨2*(phaseValue P.gen d).x,0⟩ : Point R) := by
  rw [←phase_even_1155 P d,show 2*d=d+d by omega,phase_add_1155]
  have H := phase_unit_1155 P d
  apply point_ext_rc <;> simp only [Point.one,Point.add,turn,Point.cmul,Point.normSq] at H ⊢ <;> grind only

theorem chord_radius_phase1155 (P : Polygon 1155) (d : Nat) :
    (Point.one.sub (P.gen.cpow d)).normSq=
      (2*(phaseValue P.gen d).y)*(2*(phaseValue P.gen d).y) := by
  have H := cpow_unit P.gen P.unit d
  have V := phase_unit_1155 P d
  have base : (Point.one.sub (P.gen.cpow d)).normSq=2-2*(P.gen.cpow d).x := by
    simp only [Point.one,Point.sub,Point.normSq] at H ⊢
    grind only
  rw [base,←phase_even_1155 P d,show 2*d=d+d by omega,phase_add_1155]
  simp only [turn,Point.cmul,Point.normSq] at V ⊢
  grind only

theorem sum_phase_shift1155 (P : Polygon 1155) (s d : Nat) :
    (P.gen.cpow s).add (P.gen.cpow ((s+d)%1155)) =
    turn (phaseValue P.gen (2*s+d)) (⟨2*(phaseValue P.gen d).x,0⟩ : Point R) := by
  rw [P.gen_pow_mod,turn_pows,phase_add_1155,phase_even_1155,←turn_assoc,←centered_sum_phase1155]
  apply point_ext_rc <;> simp only [Point.add,Point.one,turn,Point.cmul] <;> grind only

theorem chord_radius_shift1155 (P : Polygon 1155) (s d : Nat) :
    ((P.gen.cpow s).sub (P.gen.cpow ((s+d)%1155))).normSq=
      (2*(phaseValue P.gen d).y)*(2*(phaseValue P.gen d).y) := by
  have V := cpow_unit P.gen P.unit s
  rw [P.gen_pow_mod,turn_pows]
  have E : (P.gen.cpow s).sub (turn (P.gen.cpow s) (P.gen.cpow d)) =
      turn (P.gen.cpow s) (Point.one.sub (P.gen.cpow d)) := by
    apply point_ext_rc <;> simp only [turn,Point.cmul,Point.one,Point.sub] <;> grind only
  rw [E,norm_turn_unit _ _ V,chord_radius_phase1155]

#print axioms phase_add_1155
#print axioms sum_phase_shift1155
#print axioms chord_radius_shift1155
end Recovery1155
