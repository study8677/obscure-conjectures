import ChartNormalize1155
import ShellCandidateSound1155

namespace Recovery1155
open IntCap AwgnCompletion Lean.Grind A359Topology A359AllOrder
open N1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

structure PhysicalPair1155 (P : Polygon 1155) (A B : Carrier) where
  distinct : A≠B
  E : PlaneSet
  G : PlaneSet
  ec : Connected E
  gc : Connected G
  er : ∀ z,E z→regular P.carriers P.marks z
  gr : ∀ z,G z→regular P.carriers P.marks z
  ea : ∀ z,E z→A.has z
  gb : ∀ z,G z→B.has z
  p : Point R
  q : Point R
  pq : p≠q
  pA : A.has p
  qA : A.has q
  pB : B.has p
  qB : B.has q
  pE : BoxClosure E p
  qE : BoxClosure E q
  pG : BoxClosure G p
  qG : BoxClosure G q

def PhysicalPair1155.swap {P : Polygon 1155} {A B : Carrier} (v : PhysicalPair1155 P A B) :
    PhysicalPair1155 P B A :=
  ⟨Ne.symm v.distinct,v.G,v.E,v.gc,v.ec,v.gr,v.er,v.gb,v.ea,v.p,v.q,v.pq,
    v.pB,v.qB,v.pA,v.qA,v.pG,v.qG,v.pE,v.qE⟩

noncomputable def chartPair_toPhysical1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    {F : PlaneSet} {A B : Nat×Nat} (W : ChartPairCorners1155 P.gen F A B) :
    PhysicalPair1155 P (labeledCarrier1155 P _ _ W.labelA) (labeledCarrier1155 P _ _ W.labelB) := by
  let T := chartToPhysical1155 P.gen n
  have r (S : PlaneSet) (reg : ∀ z,S z→GraphRegular P.gen z) (z : Point R) (h : T.image S z) :
      regular P.carriers P.marks z := by
    rw [←(chart_to_physical_sets1155 P n).2]
    exact reg _ h
  have on {K : Nat×Nat} (h : IsLabel K.1 K.2) (z : Point R) (p : chartPower P.gen K.1 K.2 z=0) :
      (labeledCarrier1155 P _ _ h).has (T.to z) := p
  have powerAt {K : Nat×Nat} (h : IsLabel K.1 K.2) (E : PlaneSet)
      (eo : ∀ z,E z→chartPower P.gen K.1 K.2 z=0)
      (x : Point R) (hE : T.image E x) : (labeledCarrier1155 P _ _ h).has x := by
    have H := on h (T.inv x) (eo _ hE)
    rwa [T.ti] at H
  refine ⟨?_,T.image W.leftEdge,T.image W.rightEdge,T.connected_image _ W.leftConn,T.connected_image _ W.rightConn,
    r _ W.leftReg,r _ W.rightReg,powerAt W.labelA _ W.leftOn,powerAt W.labelB _ W.rightOn,
    T.to W.p,T.to W.q,?_,on W.labelA _ W.pA,on W.labelA _ W.qA,on W.labelB _ W.pB,on W.labelB _ W.qB,
    T.closure_image _ _ W.pL,T.closure_image _ _ W.qL,T.closure_image _ _ W.pR,T.closure_image _ _ W.qR⟩
  · intro e
    apply W.distinct
    funext z
    rw [←labelCarrier_chartPower_recovered1155 P _ _ W.labelA,←labelCarrier_chartPower_recovered1155 P _ _ W.labelB,e]
  · intro h
    have e := congrArg T.inv h
    rw [T.it,T.it] at e
    exact W.pq e

theorem labeled_sorted_chord1155 (P : Polygon 1155) (u v : Fin 1155) (uv : u≠v)
    (h : IsLabel (min u.val v.val) (max u.val v.val)) :
    labeledCarrier1155 P _ _ h=P.chord u v uv := by
  by_cases e : u.val≤v.val
  · revert h
    rw [Nat.min_eq_left e,Nat.max_eq_right e]
    intro h
    rfl
  · have o : v.val≤u.val := by omega
    revert h
    rw [Nat.min_eq_right o,Nat.max_eq_left o]
    intro h
    exact chord_symmetry_model1155 P u v uv

theorem chart_shell_survivor1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (S : Covers seedBox (P.gen.scalePow (seedScale:R)))
    (ph : ∀ j<1155,(phaseHighBox (j+1)).x.hi<(phaseHighBox j).x.lo)
    (py : ∀ j,0<j→j<1155→0<(phaseHighBox j).y.lo)
    (d e i : Nat) (dp : 0<d) (de : d≤e) (eb : e≤577) (ib : i<shellSlots1155 d e)
    (C : Cut) (cert : rootCutOK d e C=true)
    (F : PlaneSet) (W : ChartPairCorners1155 P.gen F (0,d) (normalizedOther1155 d e i)) :
    (cutL C≤i∧i<cutM C) ∨ (cutK C≤i∧i<cutH C) := by
  let k := shellStart1155 d e i
  let u : Fin 1155 := ⟨k,by unfold k shellStart1155 unphase;omega⟩
  let v : Fin 1155 := ⟨(k+e)%1155,by omega⟩
  have j : u≠v := by
    intro j
    have h := congrArg Fin.val j
    change k=(k+e)%1155 at h
    unfold k shellStart1155 unphase at h
    omega
  have ef := labeled_sorted_chord1155 P u v j W.labelB
  have Y := chartPair_toPhysical1155 P n W
  change PhysicalPair1155 P _ (labeledCarrier1155 P (min u.val v.val) (max u.val v.val) W.labelB) at Y
  rw [ef] at Y
  obtain ⟨z,zE,_⟩ := Y.pE 1 (by grind only)
  exact normalized_1155_shell_candidate_sound P S ph py d e i dp de eb ib C cert Y.E Y.ec
    Y.p Y.q z Y.pq Y.pE Y.qE zE Y.er Y.distinct Y.pA Y.qA Y.pB Y.qB Y.ea

#print axioms chart_shell_survivor1155
end Recovery1155
