import AWGNFourteenthHistoryAbsorbsAllGuardsFamilyRetainedFullSpan
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFourPureThenHeadGuardLineCloses

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_then_head_all_guards_two_retained_full_span {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (kl : k≠l) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (c : Fin B.b→R) (cp : ∀ d,0<c d)
    (opp : X.val=(fun a=> -(AwgnFieldProjection.coordinates (fun d=>v (B.D d)) c a)))
    (qg : ∀ z,dot (P.cov j).pk.val (v (B.D z))=0)
    (kp : 0<(P.cov k).pk.weight) (kv : (P.cov k).pk.val=(fun _=>0))
    (lp : 0<(P.cov l).pk.weight) (lv : (P.cov l).pk.val=(fun _=>0)) (yz : ∀ i,y i=(fun _=>0)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  have da d a : B.D d≠Ac a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm a)
  have eg (d' : Fin B.b) a : dot (E a) (v (B.D d'))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d'))=0) (qg d')
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d'))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d')
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d') a) a
  have apart U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) b : U≠Ac b :=
    Fin.addCases (motive:=fun b=>U≠A b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using ui a)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using uj a) (Fin.cast ar.symm b)
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b a : dot (v (B.A z b)) (P.cov a).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z b).2.1 0 (Fin.castAdd f a)
  have eRaw z (zi : z≠i) (zj : z≠j) a b : dot (E a) (v (B.A z b))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0) ((dot_comm _ _).trans (tp z b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z (Ne.symm zi) a.succ b)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z (Ne.symm zj) a.succ b) a) a
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have ni a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  have nj a : I a≠j := Fin.cases (motive:=fun a=>I a≠j) kj (fun _=>lj) a
  have pos a : 0<(P.cov (I a)).pk.weight :=
    Fin.cases (motive:=fun a=>0<(P.cov (I a)).pk.weight) kp (fun _=>lp) a
  have zero a : (P.cov (I a)).pk.val=(fun _=>0) :=
    Fin.cases (motive:=fun a=>(P.cov (I a)).pk.val=(fun _=>0)) kv (fun _=>lv) a
  exact B.history_absorbs_all_guards_family_retained_full_span I (twoRetainedOwners_injective kl) pick
    (B.two_retained_tail_pick_independent k l kl) P K0 sp y yl (by omega)
    Lc mem inj (fun a=>apart _ (B.fa a i) (B.fa a j))
    (fun a b=>apart _ (B.dis (I a) i (ni a) b) (B.dis (I a) j (nj a) b)) da H.pInd H.pW
    (fun a=>eRaw (I a) (ni a) (nj a)) (fun a d=>eg d a) pos zero yz σ ss X xz c cp opp

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
