import AWGNFourteenthFourPairSecondaryFullCanonical
import AWGNPhysicalHistoryTwoCenteredPairsTerminal
import AWGNCenteredCoverCastSites

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankFourOpposedFamilyPacketSeven.full_secondary_terminal
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {I : Fin 2→Fin B.q}
    (R₀ : RankFourOpposedFamilyPacketSeven H I) (res : R₀.FullActiveCircuit)
    (ii : Function.Injective I) (ni : ∀ k,I k≠i) (nj : ∀ k,I k≠j) (pp : ∀ u,B.k u=1)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨wz,wz2,x,z,xp,zp,bal,ind,qY⟩ := R₀.full_secondary_canonical res
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let p := fun k=>(P.cov (I k)).pk
  let e k : B.k (I k)+1=2 := congrArg (fun t=>t+1) (pp (I k))
  let C := fun k (u : Fin 2)=>B.A (I k) (Fin.cast (e k).symm u)
  let q := fun k=>(p k).castSites (e k)
  let Q := fun k=>(p k).val
  let T := fun k=>v (C k 1)
  let probe := joinVectors Q (joinVectors E T)
  have qv k : (q k).val=(p k).val := (p k).castSites_val (e k)
  have qz k : (q k).weight=0 := ((p k).castSites_weight (e k)).trans (wz2 k)
  have cg k u : C k u∈base := B.am (I k) _
  have ci k : Function.Injective (C k) := by
    intro a b h
    exact Fin.ext (congrArg (fun u : Fin (B.k (I k)+1)=>u.val) (B.ai (I k) h))
  have cd k l (ne : k≠l) a b : C k a≠C l b := B.dis (I k) (I l) (fun e=>ne (ii e)) _ _
  have ca k u a : C k u≠A a := Fin.addCases (motive:=fun a=>C k u≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis (I k) i (ni k) (Fin.cast (e k).symm u) a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis (I k) j (nj k) (Fin.cast (e k).symm u) a) a
  let pick : Fin 2→Sigma (fun i : Fin B.q=>Fin (B.k i+1)) := fun k=>⟨I k,Fin.cast (e k).symm 1⟩
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have g := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o
    (fun D=>D∈base) B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    pick id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tq k (l : Fin B.q) : dot (T k) (P.cov l).pk.val=0 := by
    simpa only [T,C,pick,Fin.addCases_left] using g.2.1 k (Fin.castAdd f l)
  have ty k u : dot (T k) (y u)=0 := by
    simpa only [T,C,pick,Fin.addCases_right] using g.2.1 k (Fin.natAdd B.q u)
  have tw u k : dot (P.W0 u) (T k)=0 := geo.2.1 _ (cg k 1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (cg k 1)) u
  have et a k : dot (E a) (T k)=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (T k)=0) ((dot_comm _ _).trans (tq k j)) ?_ a
    intro a
    refine Fin.addCases (motive:=fun a=>dot (E a.succ) (T k)=0) ?_ ?_ a
    · intro a;simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using
        B.ao i (I k) (Ne.symm (ni k)) a.succ (Fin.cast (e k).symm 1)
    · intro a;simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using
        B.ao j (I k) (Ne.symm (nj k)) a.succ (Fin.cast (e k).symm 1)
  have tn k : ∃ u,T k u≠0 := by
    apply Classical.byContradiction
    intro h
    let z : Fin (B.k (I k)) := ⟨0,B.kpos (I k)⟩
    have eq : z.succ=Fin.cast (e k).symm (1:Fin 2) := Fin.ext rfl
    let a : Fin (B.k (I k))→R := fun i=>if i=z then 1 else 0
    have a0 j : coordinates (fun i=>v (B.A (I k) i.succ)) a j=0 := by
      unfold coordinates
      have e : (fun i=>a i*v (B.A (I k) i.succ) j)=(fun _=>0) := by
        funext i
        by_cases g:i=z
        · subst i
          have hz : T k j=0 := Classical.byContradiction (fun ne=>h ⟨j,ne⟩)
          change v (B.A (I k) (Fin.cast (e k).symm 1)) j=0 at hz
          rw [eq,hz,AwgnFieldToolkit.mul_zero]
        · simp only [a,g,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_zero]
    have e := B.tail_independent (I k) a a0 z
    simp only [a,ite_true] at e
    grind only
  have ti : CoordinateIndependent T := AwgnFieldProjection.orthogonal_independent T (fun k hz=>by
    obtain ⟨j,h⟩ := tn k
    exact h (AwgnFieldProjection.dot_self_eq_zero _ hz j)) (fun k l ne=>B.ao (I k) (I l) (fun e=>ne (ii e)) _ _)
  have ei : CoordinateIndependent probe := AwgnFieldProjection.independent_orthogonal_join _ _ ind
    (AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd ti et)
    (fun k a=>Fin.addCases (motive:=fun a=>dot (Q k) (joinVectors E T a)=0)
      (fun a=>by simpa only [joinVectors,Fin.addCases_left] using
        (dot_comm _ _).trans (H.pOther a (I k) (ni k) (nj k)))
      (fun a=>by simpa only [joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (tq a (I k))) a)
  have probeW u a : dot (P.W0 u) (probe a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (probe a)=0)
    (fun k=>by simpa only [probe,joinVectors,Fin.addCases_left] using (p k).Wval u)
    (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 u) (probe (Fin.natAdd 2 a))=0)
      (fun a=>by simpa only [probe,joinVectors,Fin.addCases_right,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [probe,joinVectors,Fin.addCases_right] using tw u a) a) a
  have probeY a u : dot (probe a) (y u)=0 := Fin.addCases (motive:=fun a=>dot (probe a) (y u)=0)
    (fun k=>by simpa only [probe,joinVectors,Fin.addCases_left] using qY k u)
    (fun a=>Fin.addCases (motive:=fun a=>dot (probe (Fin.natAdd 2 a)) (y u)=0)
      (fun a=>by simpa only [probe,joinVectors,Fin.addCases_right,Fin.addCases_left] using H.pY a u)
      (fun a=>by simpa only [probe,joinVectors,Fin.addCases_right] using ty a u) a) a
  let τ := fun t=>R₀.σ t+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (R₀.ss t) H.J
  let Lτ := fun (U : Nat→R) (a : R) (h : RealConverges U a)=>limit_along_strict_steps U a h τ ts
  let U := fun t=>coordinates (fun a=>Z (τ t) (A a)) (H.α (R₀.σ t))
  let Q' := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R₀.head.p a)) (R₀.head.hp t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q' t) 0
  have pol X (hm : X∈base) (da : ∀ a,X≠A a) (z : ω X=0) : dot (v X) R₀.x≤0 := by
    let wx := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) X) 0
    have h := normalized_relative_pair_score_nonpositive _ Q' (fun t=>Z (τ t) X) κ wx K R₀.Ω 0 R₀.x (v X)
      (R₀.head.external_relative X hm da) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>le_of_lt (compact_weight_positive _ _)) R₀.wL (z ▸ Lτ _ _ (P.iw _ hm))
      (by rw [AwgnFieldToolkit.mul_zero]) R₀.xL (fun j=>Lτ _ _ (P.iv _ hm j))
    exact (dot_comm R₀.x (v X)) ▸ h
  let L := H.stageAfter sp 0
  let X : HistoricalCompactOn L P.W0 ω v R₀.σ := ⟨R₀.Ω,R₀.x,R₀.head,R₀.wL,R₀.xL,R₀.xG,R₀.mass,R₀.xW,R₀.xE,pol⟩
  have ready k : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base) (C k) s K P.H P.Q P.S P.G P.frame v (q k)) := by
    obtain ⟨p⟩ := (P.cov (I k)).centered P.WL P.frame (B.am (I k)) (wz2 k) (B.lp (I k)) (B.lm (I k)) (B.lz (I k))
      (fun a=>P.iv _ (B.am (I k) a))
    exact ⟨p.castSites (e k)⟩
  let rates k := Classical.choice (ready k)
  let r : Fin 2→R := Fin.cases x (fun _ : Fin 1=>z)
  have rp k : 0<r k := Fin.cases (motive:=fun k=>0<r k) xp (fun _=>zp) k
  have op : coordinates (fun i=>(q i).val) r=(fun j=> -(X.val j)) := by
    funext j
    rw [awgn_coordinates_two,qv,qv]
    have h := bal j
    change x*(p 0).val j+z*(p 1).val j= -R₀.x j
    grind only
  exact physical_history_two_centered_pairs_terminal_seven L R₀.σ R₀.ss X wz H.mem H.inj C cg ci ca cd q rates qz r rp op
    B.F B.fm H.fdis (fun u k a=>B.fa u (I k) _) y yl (by simp only [pp])
    (by simpa only [qv,probe,Q,T] using ei)
    (fun i j=>by simpa only [qv,probe,Q,T] using probeW i j)
    (fun i j=>by simpa only [qv,probe,Q,T] using probeY i j) P.WL K0 sp P.iw P.iv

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
