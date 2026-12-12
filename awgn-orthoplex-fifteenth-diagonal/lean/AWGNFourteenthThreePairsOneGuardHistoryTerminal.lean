import AWGNFourteenthThreePairsOneGuardFamilyInputs
import AWGNOneMacroHistorySolveSevenResidual
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_one_guard_history_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (ha : B.a=3) (pp : ∀ i,B.k i=1)
    (g l : Fin B.b) (lg : l≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (pz : ∀ i,(P.cov i).pk.weight=0) :
    let H : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun i : Fin 3=>(P.cov (Fin.cast hq.symm i)).pk.val) (fun _ : Fin 1=>v (B.D g))
    ∀ (w : Fin 4→R),
      (∀ i,0<w i) → coordinates H w=(fun _=>0) →
      CoordinateIndependent (fun i : Fin 3=>H i.succ) →
      (∀ i j,dot (H i) (y j)=0) →
      (∀ i,dot (H i) (v (B.D l))=0) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro H w wp wz Ei Hy Hd
  obtain ⟨C,Y,cg,ci,cd,fa,da,headAt,gets⟩ := B.three_pairs_one_guard_family_inputs hq g pp P K0 pz
  let E := fun i : Fin 3=>H i.succ
  let pick (i : Fin 3) := B.pick (Fin.cast ha.symm i)
  let T : Fin 3→Fin (n+7)→R := fun i=>v (B.A (pick i).1 (pick i).2)
  let good := fun D=>D∈base
  have tr k := gets (pick k).1 (pick k).2
  let select k := Classical.choose (tr k)
  let sub k := Classical.choose (Classical.choose_spec (tr k))
  let pick' (i : Fin 3) : Sigma (fun k=>Fin (threePairsOneGuardRank k+1)) := ⟨select i,sub i⟩
  have pickEq i : C (pick' i).1 (pick' i).2=B.A (pick i).1 (pick i).2 :=
    Classical.choose_spec (Classical.choose_spec (tr i))
  have Ti : CoordinateIndependent T :=
    independent_rows_cast ha.symm (fun i=>v (B.A (B.pick i).1 (B.pick i).2)) B.ei
  have geo := simplex_family_compact_pair_geometry (fun k=>B.k k+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    pick id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have TH j i : dot (T j) (H i)=0 :=
    Fin.addCases (m:=3) (n:=1) (motive:=fun i=>dot (T j) (H i)=0)
      (fun i=>by simpa only [H,T,Fin.addCases_left] using geo.2.1 j (Fin.castAdd f (Fin.cast hq.symm i)))
      (fun i=>by simpa only [H,T,Fin.addCases_right] using B.ed (pick j).1 (pick j).2 g) i
  let Head := joinVectors E T
  have ind : CoordinateIndependent Head :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ei Ti (fun i j=>(dot_comm _ _).trans (TH j i.succ))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have nrm X (mem : X∈base) i : dot (P.W0 i) (v X)=0 :=
    geom.2.1 _ mem _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ mem) i
  have HW i j : dot (P.W0 i) (H j)=0 :=
    Fin.addCases (m:=3) (n:=1) (motive:=fun j=>dot (P.W0 i) (H j)=0)
      (fun j=>by simpa only [H,Fin.addCases_left] using (P.cov (Fin.cast hq.symm j)).pk.Wval i)
      (fun _=>by simpa only [H,Fin.addCases_right] using nrm _ (B.dm g) i) j
  have hw i j : dot (P.W0 i) (Head j)=0 :=
    Fin.addCases (motive:=fun j=>dot (P.W0 i) (Head j)=0)
      (fun j=>by simpa only [Head,joinVectors,Fin.addCases_left,E] using HW i j.succ)
      (fun j=>by simpa only [Head,joinVectors,Fin.addCases_right,T] using nrm _ (B.am (pick j).1 (pick j).2) i) j
  have hy i j : dot (Head i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (y j)=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left,E] using Hy i.succ j)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right,T] using geo.2.1 i (Fin.natAdd B.q j)) i
  have hd i : dot (Head i) (v (B.D l))=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (v (B.D l))=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left,E] using Hd i.succ)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right,T] using B.ed (pick i).1 (pick i).2 l) i
  let q := fun i : Fin 3=>w i.succ/w 0
  have qp i : 0<q i := (dual_positive_quantities_nonzero _ _ (wp i.succ) (wp 0)).2.2.2
  have bal : coordinates E q=(fun j=> -(H 0 j)) := by
    funext j
    have eq : q=(fun i=>(1/w 0)*w i.succ) := funext (fun i=>by dsimp [q];grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have z := congrFun wz j
    change finSum (fun i=>w i*H i j)=0 at z
    rw [AwgnFieldProjection.finSum_succ] at z
    change w 0*H 0 j+coordinates E (fun i=>w i.succ) j=0 at z
    have n : w 0≠0 := by have p:=wp 0;grind only
    have aux := div_mul_cancel (a:=(1:R)) n
    have t := congrArg (fun u:R=>u*(1/w 0)) z
    grind only
  let M (i : Fin 7) := C (threePairsOneGuardOwner i) (threePairsOneGuardSlot i)
  have M_g i : M i∈base := cg _ _
  have Mi : Function.Injective M := by
    intro i j e
    let owner := threePairsOneGuardOwner
    let slot := threePairsOneGuardSlot
    let idx := threePairsOneGuardIndex
    have ow : owner i=owner j := Classical.byContradiction (fun h=>cd _ _ h _ _ e)
    have align (i j : Fin 4) (e : i=j) (u : Fin (threePairsOneGuardRank i+1)) (v : Fin (threePairsOneGuardRank j+1))
        (eq : C i u=C j v) : idx i u=idx j v := by
      subst j
      rw [ci _ eq]
    have eq := align _ _ ow (slot i) (slot j) e
    simpa only [idx,owner,slot,threePairsOneGuard_index_owner_slot] using eq
  obtain ⟨act⟩ := physical_three_pairs_one_guard_activate P.frame v C cg ci cd Y sp pick' q qp
    (by simpa only [headAt,pickEq,E,T,Head] using ind)
    (by simpa only [headAt,E] using bal)
  have heads : joinVectors (fun i : Fin 3=>(Y i.succ).prepare.head) (fun i=>v (C (pick' i).1 (pick' i).2))=Head := by
    simp only [headAt,pickEq,Head,E,T,H]
  let act' : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M Head :=
    heads ▸ act
  let D₀ : Fin 1→CentroidBlock m := fun _=>B.D l
  have oneI : Function.Injective (fun _ : Fin 1=>l) := fun i j _=>Fin.ext (by have p:=i.isLt;have q:=j.isLt;omega)
  have dInd : CoordinateIndependent (fun i=>v (D₀ i)) :=
    independent_injective_owner_subframe _ B.dd (fun _ : Fin 1=>l) (fun _ _ h=>oneI h)
  let st : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame
      ω v B.F y 0 1 :=
    ⟨7,6,by decide,M,Head,D₀,by decide,M_g,Mi,(fun i j=>fa i _ _),fun _=>B.dm l,
      (fun i j _=>oneI (show l=l from rfl)),(fun _ i=>da l lg _ _),fun _ j=>B.df l j,fun _=>B.dz l,
      ind,hw,(fun i _=>hd i),hy,dInd,(fun i j ne=>(ne (oneI rfl)).elim),act'⟩
  have out := OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl 1 st
  simpa only [show (1+f)-0=f+1 by omega] using out

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
