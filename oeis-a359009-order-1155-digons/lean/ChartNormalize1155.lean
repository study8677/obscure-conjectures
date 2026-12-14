import ChartDigon1155
import ModelNormalize1155

namespace N1155
open IntCap AwgnCompletion Lean.Grind A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

noncomputable def ChartPairCorners1155.orbit {a : Point R} {F : PlaneSet} {A B : Nat×Nat}
    (S : ChartPairCorners1155 a F A B) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) :
    ChartPairCorners1155 a ((orbitHomeo a k f u d).image F)
      (labelMap1155 k f A) (labelMap1155 k f B) := by
  let T := orbitHomeo a k f u d
  have same (P : Nat×Nat) (h : IsLabel P.1 P.2) (z : Point R) :
      chartPower a (labelMap1155 k f P).1 (labelMap1155 k f P).2 (T.to z)=chartPower a P.1 P.2 z :=
    orbit_power a u ord d k f P.1 P.2 (by have := h.1;have := h.2;omega) h.2 z
  have pow (P : Nat×Nat) (h : IsLabel P.1 P.2) (z : Point R)
      (on : chartPower a P.1 P.2 (T.inv z)=0) :
      chartPower a (labelMap1155 k f P).1 (labelMap1155 k f P).2 z=0 := by
    have w := same P h (T.inv z)
    rwa [T.ti,on] at w
  have reg (E : PlaneSet) (j : ∀ z,E z→GraphRegular a z) (z : Point R) (hz : T.image E z) :
      GraphRegular a z := by
    have v := (orbit_regular a u ord d k f (T.inv z)).mpr (j _ hz)
    rwa [T.ti] at v
  have front (E : PlaneSet) (j : ∀ z,E z→FrontierOf F z) (z : Point R) (hz : T.image E z) :
      FrontierOf (T.image F) z := by
    have v := (T.frontier_image F (T.inv z)).mpr (j _ hz)
    rwa [T.ti] at v
  refine {
    labelA := labelAct_label k f S.labelA, labelB := labelAct_label k f S.labelB
    distinct := ?_
    leftEdge := T.image S.leftEdge, rightEdge := T.image S.rightEdge
    leftConn := T.connected_image _ S.leftConn, rightConn := T.connected_image _ S.rightConn
    leftReg := reg _ S.leftReg, rightReg := reg _ S.rightReg
    leftOn := fun z h=>pow A S.labelA z (S.leftOn _ h)
    rightOn := fun z h=>pow B S.labelB z (S.rightOn _ h)
    leftFront := front _ S.leftFront, rightFront := front _ S.rightFront
    p := T.to S.p, q := T.to S.q
    pq := fun e=>S.pq ((T.it _).symm.trans ((congrArg T.inv e).trans (T.it _)))
    pA := (same A S.labelA S.p).trans S.pA, qA := (same A S.labelA S.q).trans S.qA
    pB := (same B S.labelB S.p).trans S.pB, qB := (same B S.labelB S.q).trans S.qB
    pL := T.closure_image _ _ S.pL, qL := T.closure_image _ _ S.qL
    pR := T.closure_image _ _ S.pR, qR := T.closure_image _ _ S.qR }
  intro h
  apply S.distinct
  funext z
  exact (same A S.labelA z).symm.trans ((congrFun h (T.to z)).trans (same B S.labelB z))

theorem graphDigon_normalized_1155 (P : A359AllOrder.Polygon 1155)
    (n : (frame P.gen).normSq≠0) (F : PlaneSet) (D : GraphDigon P.gen F) :
    ∃ (d e i k : Nat) (f : Bool), 0<d ∧ d≤e ∧ e≤577 ∧ i<(1155-(d+e)%2)/2+1 ∧
    Nonempty (ChartPairCorners1155 P.gen ((orbitHomeo P.gen k f P.unit n).image F)
      (0,d) (normalizedOther1155 d e i)) := by
  obtain ⟨A,B,⟨S⟩⟩ := graphDigon_chart_corners_1155 P n F D
  obtain ⟨a⟩ := each_shortLabel1155 A.1 A.2 S.labelA
  obtain ⟨b⟩ := each_shortLabel1155 B.1 B.2 S.labelB
  have normalize {U V : Nat×Nat} (a : ShortLabel1155 U) (b : ShortLabel1155 V)
      (X : ChartPairCorners1155 P.gen F U V) (h : a.len≤b.len) :
      ∃ (d e i k : Nat) (f : Bool), 0<d ∧ d≤e ∧ e≤577 ∧ i<(1155-(d+e)%2)/2+1 ∧
      Nonempty (ChartPairCorners1155 P.gen ((orbitHomeo P.gen k f P.unit n).image F)
        (0,d) (normalizedOther1155 d e i)) := by
    obtain ⟨i,k,f,hi,hA,hB⟩ := normalize_short_labels1155 a b
    have Y := X.orbit P.unit P.period n k f
    rw [hA,hB] at Y
    exact ⟨a.len,b.len,i,k,f,a.lp,h,b.lb,hi,⟨Y⟩⟩
  by_cases h : a.len≤b.len
  · exact normalize a b S h
  · exact normalize b a S.swap (by omega)

#print axioms graphDigon_normalized_1155
end N1155
