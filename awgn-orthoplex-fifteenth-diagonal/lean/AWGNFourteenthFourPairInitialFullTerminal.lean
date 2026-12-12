import AWGNPhysicalFourCenteredPairsTerminal
import AWGNCenteredCoverCastSites
import AWGNFourteenthFourPairFinalCircuitRoutes
import AWGNSimplexFamilyCompactPairGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 26000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_pair_initial_full_terminal
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (pp : ∀ i,B.k i=1) {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (J : Fin 4→Fin B.q) (Ji : Function.Injective J) (c : Fin 4→R)
    (jz : ∀ i,(P.cov (J i)).pk.weight=0) (cp : ∀ i,0<c i)
    (cz : coordinates (fun i=>(P.cov (J i)).pk.val) c=(fun _=>0))
    (bas : CoordinateIndependent (fun i=>(P.cov (J (omitFamilyIndex 0 i))).pk.val))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (orth : ∀ i j,dot (P.cov (J i)).pk.val (y j)=0) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let e k : B.k (J k)+1=2 := congrArg (fun u=>u+1) (pp (J k))
  let C := fun k (i : Fin 2)=>B.A (J k) (Fin.cast (e k).symm i)
  let p := fun k=>(P.cov (J k)).pk
  let q := fun k=>(p k).castSites (e k)
  let T := fun k=>v (C k 1)
  let E := fun i : Fin 3=>(p i.succ).val
  let Hd := joinVectors E T
  have qv k : (q k).val=(p k).val := (p k).castSites_val (e k)
  have qz k : (q k).weight=0 := ((p k).castSites_weight (e k)).trans (jz k)
  have cg k j : C k j∈base := B.am (J k) _
  have ci k : Function.Injective (C k) := by
    intro a b h
    have j := B.ai (J k) h
    exact Fin.ext (congrArg (fun u : Fin (B.k (J k)+1)=>u.val) j)
  have cd k l (ne : k≠l) a b : C k a≠C l b := B.dis (J k) (J l) (fun e=>ne (Ji e)) _ _
  let pick : Fin 4→Sigma (fun i : Fin B.q=>Fin (B.k i+1)) := fun k=>⟨J k,Fin.cast (e k).symm 1⟩
  have g := simplex_family_compact_pair_geometry (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have TE a b : dot (T a) (E b)=0 := by
    simpa only [T,E,p,C,pick,Fin.addCases_left] using g.2.1 a (Fin.castAdd f (J b.succ))
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,C,pick,Fin.addCases_right] using g.2.1 a (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW i j : dot (P.W0 i) (T j)=0 := geo.2.1 _ (cg j 1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (cg j 1)) i
  have Tnz k : ∃ u,T k u≠0 := by
    apply Classical.byContradiction
    intro h
    let z : Fin (B.k (J k)) := ⟨0, B.kpos (J k)⟩
    have es : z.succ=Fin.cast (e k).symm (1:Fin 2) := Fin.ext rfl
    let a : Fin (B.k (J k))→R := fun i=>if i=z then 1 else 0
    have a0 j : coordinates (fun i=>v (B.A (J k) i.succ)) a j=0 := by
      unfold coordinates
      have q : (fun i=>a i*v (B.A (J k) i.succ) j)=(fun _=>0) := by
        funext i
        by_cases h' : i=z
        · subst i
          have h0 : T k j=0 := Classical.byContradiction (fun ne=>h ⟨j,ne⟩)
          change v (B.A (J k) (Fin.cast (e k).symm 1)) j=0 at h0
          rw [es,h0,AwgnFieldToolkit.mul_zero]
        · simp only [a,h',ite_false,AwgnFieldToolkit.zero_mul]
      rw [q,AwgnFieldProjection.finSum_zero]
    have q := B.tail_independent (J k) a a0 z
    simp only [a,ite_true] at q
    grind only
  have ti : CoordinateIndependent T := AwgnFieldProjection.orthogonal_independent T (fun k hz=>by
    obtain ⟨i,h⟩ := Tnz k
    exact h (AwgnFieldProjection.dot_self_eq_zero _ hz i))
    (fun k l ne=>B.ao (J k) (J l) (fun e=>ne (Ji e)) _ _)
  have ei : CoordinateIndependent E := by
    have e : (fun i : Fin 3=>(P.cov (J (omitFamilyIndex 0 i))).pk.val)=E := by
      funext i
      have h : omitFamilyIndex (0:Fin 4) i=i.succ := by
        apply Fin.ext
        change (if i.val<0 then i.val else i.val+1)=i.val+1
        simp only [Nat.not_lt_zero,ite_false]
      rw [h]
    exact e ▸ bas
  have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ ei ti
    (fun i j=>(dot_comm _ _).trans (TE j i))
  have hw i j : dot (P.W0 i) (Hd j)=0 :=
    Fin.addCases (motive:=fun j=>dot (P.W0 i) (Hd j)=0)
      (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left] using (p j.succ).Wval i)
      (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_right] using TW i j) j
  have hy i j : dot (Hd i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (Hd i) (y j)=0)
      (fun i=>by simpa only [Hd,joinVectors,Fin.addCases_left] using orth i.succ j)
      (fun i=>by simpa only [Hd,joinVectors,Fin.addCases_right] using TY i j) i
  let r := fun i : Fin 3=>c i.succ/c 0
  have rp i : 0<r i := (dual_positive_quantities_nonzero _ _ (cp i.succ) (cp 0)).2.2.2
  have op : coordinates E r=(fun j=> -((p 0).val j)) := by
    funext j
    have eq : r=(fun i=>(1/c 0)*c i.succ) := funext (fun i=>by dsimp [r];grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have h := congrFun cz j
    change finSum (fun i=>c i*(p i).val j)=0 at h
    rw [AwgnFieldProjection.finSum_succ] at h
    change c 0*(p 0).val j+coordinates E (fun i=>c i.succ) j=0 at h
    have n : c 0≠0 := by have p:=cp 0;grind only
    have g := div_mul_cancel (a:=(1:R)) n
    have he := congrArg (fun u:R=>u*(1/c 0)) h
    grind only
  have ready k : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base) (C k) s K P.H P.Q P.S P.G P.frame v (q k)) := by
    obtain ⟨r⟩ := (P.cov (J k)).centered P.WL P.frame (B.am (J k)) (jz k) (B.lp (J k)) (B.lm (J k)) (B.lz (J k))
      (fun a=>P.iv _ (B.am (J k) a))
    exact ⟨r.castSites (e k)⟩
  let rates k := Classical.choice (ready k)
  exact physical_four_centered_pairs_terminal_seven C cg ci cd q rates qz r rp
    (by simpa only [qv,E] using op) B.F B.fm (fun i k a=>B.fa i (J k) _) y yl
    (by simpa only [qv,Hd,E,T] using hi) (fun i j=>by simpa only [qv,Hd,E,T] using hw i j)
    (fun i j=>by simpa only [qv,Hd,E,T] using hy i j) P.WL K0 sp P.iw P.iv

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
