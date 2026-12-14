import PhaseGeometry1155
import RootCutSound1155
import CrossPowerProduct1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

theorem phase_congr_mod1155 (P : Polygon 1155) (u v : Nat) (e : u%2310=v%2310) :
    phaseValue P.gen u=phaseValue P.gen v := by
  have z : u%2=v%2 := by omega
  have y : phaseHighIx u=phaseHighIx v := by unfold phaseHighIx;omega
  simp only [phaseValue,z,y]

def shellStart1155 (d e i : Nat) : Nat := unphase d e (shellIx1155 d e i)

theorem shellStart_phase1155 (d e i : Nat) (db : d≤577) (eb : e≤577)
    (ib : i<shellSlots1155 d e) :
    (2*shellStart1155 d e i+e)%2310=(d+shellIx1155 d e i)%2310 := by
  have b : shellIx1155 d e i≤1155 := shellIx_bound1155 ib
  unfold shellStart1155 unphase shellIx1155 at *
  omega

theorem center_distance_shell1155 (P : Polygon 1155) (d e i : Nat) (db : d≤577) (eb : e≤577)
    (ib : i<shellSlots1155 d e) :
    let k := shellStart1155 d e i
    let A := Point.one.add (P.gen.cpow d)
    let B := (P.gen.cpow k).add (P.gen.cpow ((k+e)%1155))
    (B.sub A).normSq=shellDvalue1155 P.gen d e i := by
  let k := shellStart1155 d e i
  let A := Point.one.add (P.gen.cpow d)
  let B := (P.gen.cpow k).add (P.gen.cpow ((k+e)%1155))
  let h := phaseValue P.gen d
  let v := phaseValue P.gen (shellIx1155 d e i)
  let p := 2*h.x
  let q := 2*(phaseValue P.gen e).x
  have arg := phase_congr_mod1155 P _ _ (shellStart_phase1155 d e i db eb ib)
  rw [phase_add_1155 P d (shellIx1155 d e i)] at arg
  have a0 : A=turn h ⟨p,0⟩ := centered_sum_phase1155 P d
  have b0 := sum_phase_shift1155 P k e
  change phaseValue P.gen (2*k+e)=turn h v at arg
  rw [arg,←turn_assoc] at b0
  change B=turn h (turn v ⟨q,0⟩) at b0
  let W := (turn v ⟨q,0⟩).sub ⟨p,0⟩
  have eq : B.sub A=turn h W := by
    rw [a0,b0]
    apply point_ext_rc <;> simp only [W,turn,Point.cmul,Point.sub] <;> grind only
  change (B.sub A).normSq=_
  rw [eq,norm_turn_unit _ _ (phase_unit_1155 P d)]
  have vt := phase_unit_1155 P (shellIx1155 d e i)
  change v.normSq=1 at vt
  change W.normSq=p*p+q*q-2*p*q*v.x
  simp only [W,turn,Point.cmul,Point.sub,Point.normSq] at vt ⊢
  grind only

theorem two_common_chord_identity1155 (n p q : Point R) (r s : R)
    (D0 : n.normSq≠0) (pq : p≠q)
    (rp : p.normSq=r) (rq : q.normSq=r)
    (sp : (p.sub n).normSq=s) (sq : (q.sub n).normSq=s) :
    n.normSq*(p.sub q).normSq=4*n.normSq*r-(n.normSq+r-s)*(n.normSq+r-s) := by
  let D := n.normSq
  let J := D+r-s
  have dc (z w : Point R) : (z.sub w).normSq=z.normSq+w.normSq-2*(w.dot z) := by
    simp only [Point.normSq,Point.dot,Point.sub]
    grind only
  have X : 2*(n.dot p)=J := by rw [dc,rp] at sp;dsimp [J,D];grind only
  have Y : 2*(n.dot q)=J := by rw [dc,rq] at sq;dsimp [J,D];grind only
  have H : n.dot p=n.dot q := by grind only
  let t := n.cross p
  let u := n.cross q
  have A := norm_dot_cross1155 n p
  have B := norm_dot_cross1155 n q
  rw [rp] at A
  rw [rq,←H] at B
  change D*r=(n.dot p)*(n.dot p)+t*t at A
  change D*r=(n.dot p)*(n.dot p)+u*u at B
  have S : t*t=u*u := by grind only
  have Z : t-u≠0 := by
    intro e
    exact pq (orient_injective1155 n p q D0 H (by change t=u;grind only))
  have N := zero_factor_right _ _ Z (show (t-u)*(t+u)=0 by grind only)
  have F := norm_dot_cross1155 n (p.sub q)
  have x0 : n.dot (p.sub q)=0 := by simp only [Point.dot,Point.sub] at H ⊢;grind only
  have y0 : n.cross (p.sub q)=t-u := by dsimp [t,u];simp only [Point.cross,Point.sub];grind only
  rw [x0,y0] at F
  have W : (2*(n.dot p))*(2*(n.dot p))=J*J := by rw [X]
  change D*(p.sub q).normSq=4*D*r-J*J
  change D*(p.sub q).normSq=0*0+(t-u)*(t-u) at F
  grind only

#print axioms center_distance_shell1155
#print axioms two_common_chord_identity1155
end Recovery1155
