import GenericHalfPhaseGeometry

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem halfVal_congr {n : Nat} (P : Polygon n) (odd : n%2=1) (a b : Nat)
    (h : a%(2*n)=b%(2*n)) : halfVal P a=halfVal P b := by
  rw [←halfVal_mod P odd a,←halfVal_mod P odd b,h]

theorem shellStart_phase_generic {n d e i : Nat} (nh : 0<n)
    (dn : d≤n) (en : e≤n) (ih : i<(n-(d+e)%2)/2+1) :
    let j := (d+e)%2+2*i
    let k := unphase n d e j
    (2*k+e)%(2*n)=(d+j)%(2*n) := by
  let j := (d+e)%2+2*i
  let k := unphase n d e j
  have kn : k<n := Nat.mod_lt _ nh
  have jp : phase n d e k=j := (slot_phase nh dn en ih).2
  have C := phase_cases (d:=d) en kn
  rw [jp] at C
  change (2*k+e)%(2*n)=(d+j)%(2*n)
  rcases C with H|H|H
  · have E : d+j=(2*k+e)+2*n := by omega
    rw [E,Nat.add_mod_right]
  · have E : 2*k+e=d+j := by omega
    rw [E]
  · have E : 2*k+e=(d+j)+2*n := by omega
    rw [E,Nat.add_mod_right]

theorem center_distance_shell_generic {n : Nat} (P : Polygon n) (odd : n%2=1)
    {d e i : Nat} (dn : d≤n) (en : e≤n) (ih : i<(n-(d+e)%2)/2+1) :
    let j := (d+e)%2+2*i
    let k := unphase n d e j
    let A := Point.one.add (P.gen.cpow d)
    let B := (P.gen.cpow k).add (P.gen.cpow ((k+e)%n))
    let p := 2*(halfVal P d).x
    let q := 2*(halfVal P e).x
    (B.sub A).normSq=p*p+q*q-2*p*q*(halfVal P j).x := by
  let j := (d+e)%2+2*i
  let k := unphase n d e j
  let A := Point.one.add (P.gen.cpow d)
  let B := (P.gen.cpow k).add (P.gen.cpow ((k+e)%n))
  let h := halfVal P d
  let v := halfVal P j
  let p := 2*h.x
  let q := 2*(halfVal P e).x
  have D := shellStart_phase_generic (by omega) dn en ih
  change (2*k+e)%(2*n)=(d+j)%(2*n) at D
  have arg := halfVal_congr P odd _ _ D
  rw [halfVal_add P d j] at arg
  have a0 : A=turn h ⟨p,0⟩ := centered_sum_generic P odd d
  have b0 := sum_phase_shift_generic P odd k e
  change halfVal P (2*k+e)=turn h v at arg
  rw [arg,←turn_assoc] at b0
  change B=turn h (turn v ⟨q,0⟩) at b0
  let W := (turn v ⟨q,0⟩).sub ⟨p,0⟩
  have eq : B.sub A=turn h W := by
    rw [a0,b0]
    apply point_ext_rc <;> simp only [W,turn,Point.cmul,Point.sub] <;> grind only
  change (B.sub A).normSq=_
  rw [eq,norm_turn_unit _ _ (halfVal_unit P d)]
  have vt := halfVal_unit P j
  change v.normSq=1 at vt
  change W.normSq=p*p+q*q-2*p*q*v.x
  simp only [W,turn,Point.cmul,Point.sub,Point.normSq] at vt ⊢
  grind only

#print axioms center_distance_shell_generic
end GeneralOddShell
