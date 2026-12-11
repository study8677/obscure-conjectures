import AWGNTwelfthRankThreeOpposedActualEntry
import AWGNTwelfthRankThreeOpposedPairTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 1150000 in
theorem TenthOpposedInitialBlendSixResidual.opposed_two_guard_forces_rank_three {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} (H : TenthOpposedInitialBlendSixResidual B i j P y) {k : Fin B.q}
    (ki : k≠i) (kj : k≠j) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) : (B.k i+B.k j)+B.k k=3 := by
  let good := fun A=>A∈base
  let E := B.opposedProbes i j (P.cov j).pk.val
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let D := fun a=>v (B.D a)
  let V := joinVectors T D
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have norm A (g : good A) i : dot (P.W0 i) (v A)=0 := geo.2.1 _ g _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ g) i
  have TVi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join T D
    (B.tail_independent k) B.dd (fun a b=>B.ed k a.succ b)
  have WV a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,T,joinVectors,Fin.addCases_left] using norm _ (B.am k b.succ) a)
    (fun b=>by simpa only [V,D,joinVectors,Fin.addCases_right] using norm _ (B.dm b) a) b
  have tE u e : dot (T u) (E e)=0 := by
    refine Fin.cases (motive:=fun e=>dot (T u) (E e)=0) ?_ ?_ e
    · change dot (v (B.A k u.succ)) (P.cov j).pk.val=0
      have g := simplex_family_compact_pair_geometry (fun z=>B.k z+1) P.W P.W0 P.WL Z P.o good
        B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
        (fun _ : Fin 1=>⟨k,u.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
      simpa only [Fin.addCases_left] using g.2.1 0 (Fin.castAdd f j)
    · intro a
      refine Fin.addCases (motive:=fun a=>dot (T u) (E a.succ)=0) ?_ ?_ a
      · intro a;simpa only [T,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki u.succ a.succ
      · intro a;simpa only [T,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj u.succ a.succ
  have ED a d : dot (E a) (D d)=0 := Fin.cases (motive:=fun a=>dot (E a) (D d)=0) (qd d)
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (D d)=0)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have EV a b : dot (E a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using ED a b) b
  let J := joinVectors E V
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd TVi EV
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using WV a b) b
  have size := AwgnFieldProjection.ambient_dimension_bound (joinVectors P.W0 J)
    (AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 Ji JW)
  change n+((B.k i+B.k j+1)+(B.k k+B.b))≤n+6 at size
  have a:=B.kpos i
  have b:=B.kpos j
  have c:=B.kpos k
  omega

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
