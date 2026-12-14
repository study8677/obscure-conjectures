import GeneralShellIndex
import AllOrderDigonPolygon

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

def halfIx (n j : Nat) : Nat := (((n+1)/2)*j)%n

noncomputable def halfVal {n : Nat} (P : Polygon n) (j : Nat) : Point R :=
  let p := P.gen.cpow (halfIx n j)
  if j%2=0 then p else ⟨-p.x,-p.y⟩

theorem halfVal_unit {n : Nat} (P : Polygon n) (j : Nat) :
    (halfVal P j).normSq=1 := by
  have h := cpow_unit P.gen P.unit (halfIx n j)
  unfold halfVal
  split
  · exact h
  · simp only [Point.normSq] at h ⊢
    grind only

theorem halfVal_add {n : Nat} (P : Polygon n) (i j : Nat) :
    halfVal P (i+j)=turn (halfVal P i) (halfVal P j) := by
  have F (k : Nat) : P.gen.cpow (halfIx n k)=P.gen.cpow (((n+1)/2)*k) := P.gen_pow_mod _
  have e : P.gen.cpow (((n+1)/2)*(i+j)) =
      turn (P.gen.cpow (((n+1)/2)*i)) (P.gen.cpow (((n+1)/2)*j)) := by
    rw [Nat.mul_add,turn_pows]
  unfold halfVal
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

theorem halfVal_even {n : Nat} (P : Polygon n) (odd : n%2=1) (d : Nat) :
    halfVal P (2*d)=P.gen.cpow d := by
  unfold halfVal
  have v : (2*d)%2=0 := by omega
  simp only [v,ite_true]
  have e : ((n+1)/2)*(2*d)=(n+1)*d := by
    rw [←Nat.mul_assoc,show ((n+1)/2)*2=n+1 by omega]
  unfold halfIx
  rw [e,Nat.add_mul,Nat.one_mul,Nat.mul_add_mod_self_left,P.gen_pow_mod]

theorem halfVal_odd_period {n : Nat} (P : Polygon n) (odd : n%2=1) :
    halfVal P n=(⟨-1,0⟩ : Point R) := by
  have e : halfIx n n=0 := by simp [halfIx]
  have f : n%2≠0 := by omega
  unfold halfVal
  simp only [e,f,ite_false,Point.cpow,Point.one]
  grind only

theorem halfVal_period {n : Nat} (P : Polygon n) (odd : n%2=1) (k : Nat) :
    halfVal P (2*n+k)=halfVal P k := by
  rw [halfVal_add]
  have e : halfVal P (2*n)=Point.one := (halfVal_even P odd n).trans P.period
  rw [e,turn_identity]

theorem halfVal_mod {n : Nat} (P : Polygon n) (odd : n%2=1) (j : Nat) :
    halfVal P (j%(2*n))=halfVal P j := by
  have multiple (k : Nat) : halfVal P ((2*n)*k)=Point.one := by
    induction k with
    | zero =>
      rw [Nat.mul_zero]
      exact (halfVal_even P odd 0)
    | succ k ih =>
      rw [Nat.mul_succ,halfVal_add,ih,halfVal_even P odd n,P.period,turn_identity]
  have eq : j%(2*n)+(2*n)*(j/(2*n))=j := Nat.mod_add_div _ _
  calc
    halfVal P (j%(2*n))=turn (halfVal P (j%(2*n))) Point.one := (turn_one_right _).symm
    _=turn (halfVal P (j%(2*n))) (halfVal P ((2*n)*(j/(2*n)))) := by rw [multiple]
    _=halfVal P (j%(2*n)+(2*n)*(j/(2*n))) := (halfVal_add _ _ _).symm
    _=halfVal P j := by rw [eq]

theorem centered_sum_generic {n : Nat} (P : Polygon n) (odd : n%2=1) (d : Nat) :
    Point.one.add (P.gen.cpow d)=
      turn (halfVal P d) (⟨2*(halfVal P d).x,0⟩ : Point R) := by
  rw [←halfVal_even P odd d,show 2*d=d+d by omega,halfVal_add]
  have H := halfVal_unit P d
  apply point_ext_rc <;> simp only [Point.one,Point.add,turn,Point.cmul,Point.normSq] at H ⊢ <;> grind only

theorem chord_radius_generic {n : Nat} (P : Polygon n) (odd : n%2=1) (d : Nat) :
    (Point.one.sub (P.gen.cpow d)).normSq=
      (2*(halfVal P d).y)*(2*(halfVal P d).y) := by
  have H := cpow_unit P.gen P.unit d
  have V := halfVal_unit P d
  have base : (Point.one.sub (P.gen.cpow d)).normSq=2-2*(P.gen.cpow d).x := by
    simp only [Point.one,Point.sub,Point.normSq] at H ⊢
    grind only
  rw [base,←halfVal_even P odd d,show 2*d=d+d by omega,halfVal_add]
  simp only [turn,Point.cmul,Point.normSq] at V ⊢
  grind only

theorem sum_phase_shift_generic {n : Nat} (P : Polygon n) (odd : n%2=1) (s d : Nat) :
    (P.gen.cpow s).add (P.gen.cpow ((s+d)%n)) =
      turn (halfVal P (2*s+d)) (⟨2*(halfVal P d).x,0⟩ : Point R) := by
  rw [P.gen_pow_mod,turn_pows,halfVal_add,halfVal_even P odd,←turn_assoc,←centered_sum_generic P odd]
  apply point_ext_rc <;> simp only [Point.add,Point.one,turn,Point.cmul] <;> grind only

theorem chord_radius_shift_generic {n : Nat} (P : Polygon n) (odd : n%2=1) (s d : Nat) :
    ((P.gen.cpow s).sub (P.gen.cpow ((s+d)%n))).normSq=
      (2*(halfVal P d).y)*(2*(halfVal P d).y) := by
  have V := cpow_unit P.gen P.unit s
  rw [P.gen_pow_mod,turn_pows]
  have E : (P.gen.cpow s).sub (turn (P.gen.cpow s) (P.gen.cpow d)) =
      turn (P.gen.cpow s) (Point.one.sub (P.gen.cpow d)) := by
    apply point_ext_rc <;> simp only [turn,Point.cmul,Point.one,Point.sub] <;> grind only
  rw [E,norm_turn_unit _ _ V,chord_radius_generic P odd]

#print axioms halfVal_mod
#print axioms sum_phase_shift_generic
#print axioms chord_radius_shift_generic
end GeneralOddShell
