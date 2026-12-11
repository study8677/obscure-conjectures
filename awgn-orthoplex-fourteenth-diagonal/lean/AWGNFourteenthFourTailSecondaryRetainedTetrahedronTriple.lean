import AWGNPhysicalTetrahedronGuardRetuneFromActualRates
import AWGNFourteenthLastSecondaryTripleTerminalSevenResidual
import AWGNFourteenthLastGuardAfterInitialActivationSevenResidual
import AWGNPhysicalPairedGuardRetuneFromActualRates
import AWGNIndependentInterleavedTriple
import AWGNPhysicalPairedRetuneFromActualRates
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 51000000 in
theorem LowOneGuardInitialActivationSevenResidual.four_tail_secondary_positive_with_retained_tetrahedron_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} (rank : B.k i+B.k j=4) (tri : B.k j=3) {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (dl : d≠l)
    (r : R) (rp : 0<r) (opp : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0)
    (dep : H.secondPositiveTriple l) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  obtain ⟨σ,ss,x,D,kz,xM,wL,xL,xG,c,b,cp,bp,ce,cInd⟩ := dep
  let D' := B.D l
  let e := v D'
  let A := B.activatesOneSites i d
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.activatesOneProbes i d
  let ρ := fun t=>H.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Sρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Sσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.stage.θ (σ t)
  let Cal := fun t=>H.stage.Cal (σ t)
  let g := fun t=>H.stage.g (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (A u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (D.p u)) (D.hp t) (U t)
  let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let PC := (p j).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let V := fun t=>coordinates (fun u=>Zρ t (C u)) (β t)
  let Vr := fun t=>orthogonalResidual (fun u=>Wρ t (QC.p u)) (QC.hp t) (V t)
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) kz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  let u := fun t=>rates.w (ρ t)
  have bc : B.k j+1=4 := by rw [tri]
  let ix := Fin.cast tri.symm
  let c1 := (ix (0:Fin 3)).succ
  let c2 := (ix (1:Fin 3)).succ
  let z := v (C c1)
  let z' := v (C c2)
  let c3 := (ix (2:Fin 3)).succ
  let z'' := v (C c3)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  let JK := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c3)) 0
  let JJ := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c2)) 0
  have xnz : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have Z : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    rw [Z] at xM
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
    grind only
  have pos (x : Fin (n+7)→R) (xn : ∃ u,x u≠0) : 0<dot x x := by
    obtain ⟨u,nu⟩ := xn
    have h := AwgnFieldProjection.dot_self_nonneg x
    apply Classical.byContradiction
    intro e
    exact nu (AwgnFieldProjection.dot_self_eq_zero x (by grind only) u)
  have qz : dot q z=0 := (dot_comm _ _).trans ((p j).Aval c1)
  have Eq e : dot (E e) q=0 := H.pJ e
  have Ez e : dot (E e) z=0 := H.pTail e c1
  let gD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D') 0
  have gDz : RealConverges gD 0 := B.dz l ▸ P.iw _ (B.dm l)
  have gDp t : 0<gD t := compact_weight_positive _ _
  have pe k : dot (p k).val e≤0 := by
    let W := fun t=>coordinates (fun u=>Z t (B.A k u)) ((p k).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p k).p u)) ((p k).h t) (W t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t D') w gD K (p k).weight 0 (p k).val e
      (covering_simplex_external_relative (p k) _ (B.dm l) (B.da l k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gDp _)) (p k).weightL gDz
      (by rw [AwgnFieldToolkit.mul_zero]) (p k).valL (P.iv _ (B.dm l))
  have dorth : dot (v (B.D d)) e=0 := by
    have eq : (p i).val=(fun u=>(-r)*v (B.D d) u) := by funext a;have L:=opp a;grind only
    have H := pe i
    rw [eq,dot_scale_left_real] at H
    have HH : r*(-dot (v (B.D d)) e)≤r*0 := by
      rw [AwgnFieldToolkit.mul_zero,show r*(-dot (v (B.D d)) e)=(-r)*dot (v (B.D d)) e by grind only]
      exact H
    have T := positive_scale_le_cancel rp HH
    have B := B.doff d l dl
    grind only
  have Ee a : dot (E a) e=0 := Fin.addCases (motive:=fun a=>dot (E a) e=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ l)
    (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using dorth) a
  have Ez' a : dot (E a) z'=0 := H.pTail a c2
  have Ez'' a : dot (E a) z''=0 := H.pTail a c3
  let QV := fiveProbeBasis q z z' z'' e
  let V2 : Fin 3→Fin (n+7)→R := fun i=>v (C (ix i).succ)
  let QE : Fin 2→Fin (n+7)→R := Fin.cases q (fun _ : Fin 1=>e)
  let Both := joinVectors QE V2
  have BI : CoordinateIndependent Both := AwgnFieldProjection.independent_orthogonal_join _ _ cInd
    (independent_rows_cast tri.symm _ (B.tail_independent j))
    (fun i a=>Fin.cases (motive:=fun i=>dot (QE i) (V2 a)=0)
      ((dot_comm _ _).trans ((p j).Aval (ix a).succ)) (fun _=>(dot_comm _ _).trans (B.ed j (ix a).succ l)) i)
  let perm : Fin 5→Fin 5 := Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (fun _ : Fin 1=>1))))
  have pi : Function.Injective perm := by
    intro a b e
    rcases five_probe_index_cases a with rfl|rfl|rfl|rfl|rfl <;> rcases five_probe_index_cases b with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | cases e
  have per : (fun i=>Both (perm i))=QV := by
    funext i
    rcases five_probe_index_cases i with rfl|rfl|rfl|rfl|rfl <;> rfl
  have QI : CoordinateIndependent QV := per ▸ independent_injective_owner_subframe Both BI perm pi
  let Head := joinVectors E QV
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd QI
    (fun i j=>Fin.cases (motive:=fun j=>dot (E i) (QV j)=0) (Eq i)
      (Fin.cases (motive:=fun j=>dot (E i) (QV j.succ)=0) (Ez i)
        (Fin.cases (motive:=fun j=>dot (E i) (QV j.succ.succ)=0) (Ez' i) (Fin.cases (motive:=fun j=>dot (E i) (QV j.succ.succ.succ)=0) (Ez'' i) (fun _=>Ee i)))) j)
  have dis a w : C a≠A w := H.jdis a w
  have gd a : D'≠A a := Fin.addCases (motive:=fun u=>D'≠A u)
    (fun u=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i u)
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right,D'] using
      (show B.D l≠B.D d from fun e=>dl (B.di e.symm))) a
  let AC : Fin ((((B.k i+1)+1)+4)+1)→CentroidBlock m := entryJoin3 A (fun j=>C (Fin.cast bc.symm j)) (fun _ : Fin 1=>D')
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (Fin.addCases (m:=(B.k i+1)+1) (n:=4) (motive:=fun w=>AC (Fin.castAdd 1 w)∈base)
      (fun w=>by simpa only [AC,entryJoin3_left] using H.mem w)
      (fun w=>by simpa only [AC,entryJoin3_middle] using B.am j (Fin.cast bc.symm w)))
    (fun _=>by simpa only [AC,entryJoin3_right] using B.dm l) w
  have alld : Function.Injective AC := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint A (fun j=>C (Fin.cast bc.symm j)) H.inj
      (fun a b eq=>Fin.ext (congrArg (fun u : Fin (B.k j+1)=>u.val) (B.ai j eq)))
      (fun a b=>Ne.symm (dis _ a))) (fun _ _ _=>Subsingleton.elim _ _)
    (fun a _=>Fin.addCases (motive:=fun a=>Fin.addCases A (fun j=>C (Fin.cast bc.symm j)) a≠D')
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (gd u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da l j (Fin.cast bc.symm u))) a)
  have Fd k w : B.F k≠AC w := Fin.addCases (motive:=fun w=>B.F k≠AC w)
    (Fin.addCases (m:=(B.k i+1)+1) (n:=4) (motive:=fun w=>B.F k≠AC (Fin.castAdd 1 w))
      (fun w=>by simpa only [AC,entryJoin3_left] using H.fdis k w)
      (fun w=>by simpa only [AC,entryJoin3_middle] using B.fa k j (Fin.cast bc.symm w)))
    (fun _=>by simpa only [AC,entryJoin3_right] using Ne.symm (B.df l k)) w
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.stage.small a)) (xG a)
  have rew l : x l= -(c*q l+b*e l) := by have ee:=ce l;grind only
  have deficit := nested_fine_macro_deficit_limit U V Pr Vr κ u K x q
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (rates.wp _))
    wL uz xL (fun j=>Sρ _ _ (rates.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A C (B.am j) dis
      α β (fun t a=>le_of_lt (PC.ap t a)) PC.am D QC)
  have br := covered_raw_within_rate (fun t a=>Z t (C a)) (p j).α s (p j).major K K0
    (p j).ap (p j).major0 (p j).majorN
    (fun t u w ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j u) (B.am j w) (fun h=>ne (B.ai j h))) (p j).majorL
  have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t ei a/(g t*α t a))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.stage.cRoom ei a
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have defAC := nested_fine_macro_deficit_limit U (fun t=>Zρ t D') Pr (fun t=>Zρ t D') κ (fun t=>gD (ρ t)) K x e
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gDp _)) wL (Sρ _ _ gDz)
    xL (fun j=>Sρ _ _ (P.iv _ (B.dm l) j)) (D.external_relative D' (B.dm l) gd)
  have defBC := nested_fine_macro_deficit_limit V (fun t=>Zρ t D') Vr (fun t=>Zρ t D') u (fun t=>gD (ρ t)) K q e
    (fun _=>le_of_lt (rates.wp _)) (fun _=>le_of_lt (gDp _)) uz (Sρ _ _ gDz)
    (fun j=>Sρ _ _ (rates.ownMacroL j)) (fun j=>Sρ _ _ (P.iv _ (B.dm l) j))
    (QC.external_relative D' (B.dm l) (B.da l j))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have en w : dot (P.W0 w) e=0 := geom.2.1 _ (B.dm l) _ _ (fun _=>le_of_lt (gDp _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) w
  let cap := P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have gR : RealConverges (fun t=>sρ t/gD (ρ t)) 0 := by
    have eq t : s t/gD t=s t*centroidRawProfile (Z t D') := by
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t D') 0
      change gD t*centroidRawProfile (Z t D')=1 at H
      have Y := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show gD t≠0 by have T:=gDp t;grind only)
      have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show gD t≠0 by have T:=gDp t;grind only)
      have S := congrArg (fun x:R=>x*(1/gD t)) H
      grind only
    have L : RealConverges (fun t=>s t/gD t) 0 := by simpa only [eq] using P.frame.1 _ (B.dm l)
    exact Sρ _ _ L
  have gRaw := raw_normal_compact_limit_preserved Wρ P.W0 fr.2.2.2.2.2.2.2.1 geom.1
    (fun i j=>Sρ _ _ (P.WL i j)) (fun t=>Zρ t D') (fun t=>gD (ρ t)) e en (fun j=>Sρ _ _ (P.iv _ (B.dm l) j))
  obtain ⟨J,θ,θp,θm,θrate,θprobe⟩ : ∃ J : Nat,∃ θ : Nat→Fin ((((B.k i+1)+1)+4)+1)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>sρ (t+J)*sρ (t+J)*
        zeroSelfDeficit (fun a=>Zρ (t+J) (AC a)) K i j*θ t j/θ t i) 0) ∧
      ∀ t i,dot (Head i) (orthogonalResidual (Wρ (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun a=>Zρ (t+J) (AC a)) (θ t)))=0 := by
    let CC := fun t (_ : Fin 1)=>Zρ t D'
    let AA := fun t a=>Zρ t (A a)
    let BB := fun t a=>Zρ t (C a)
    let RA := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (AA t a)
    let RB := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (BB t a)
    let RC := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (CC t a)
    have ret := multistage_card_four_guard_exact_retune_from_actual_rates bc c1 c2 c3 rfl rfl rfl E q z z' z'' e H.pInd QI Eq Ez Ez' Ez'' Ee
      AA BB CC RA RB RC sρ κ g u I JJ JK (fun t=>gD (ρ t)) K c b (-(dot x q)) (-(dot x e)) (-(dot q e)) cp bp
      (fun t=>H.stage.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _)
      (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _) (fun _=>gDp _) gap α β Cal
      (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) PC.ap PC.am cRoom
      (fun a b=>Sσ _ _ (H.stage.cL a b))
      (fun b=>Sρ _ _ (rates.macroL b))
      (fun b=>Sρ _ _ (rates.rawScaledL c1 b)) (fun b=>Sρ _ _ (rates.rawScaledL c2 b)) (fun b=>Sρ _ _ (rates.rawScaledL c3 b))
      gRaw (fun b=>by
        rw [←rew b]
        have Eq t : coordinates (RA t) (α t)=G t := by
          unfold G U RA AA
          rw [weighted_projection_residual_commute]
        simpa only [Eq] using xG b)
      (Sρ _ _ (rates.fine c1)) (Sρ _ _ (rates.fine c2)) (Sρ _ _ (rates.fine c3))
      (fun a=>Sσ _ _ (H.stage.sr a)) (fun a=>Sρ _ _ (rates.scaleRoom a)) gR
      (fun t i j ne=>cap _ _ _ (H.mem i) (H.mem j) (fun eq=>ne (H.inj eq)))
      (fun t a b ne=>cap _ _ _ (B.am j a) (B.am j b) (fun eq=>ne (B.ai j eq)))
      (fun t a b=>cap _ _ _ (H.mem a) (B.am j b) (Ne.symm (H.jdis b a)))
      (fun t i _=>cap _ _ _ (H.mem i) (B.dm l) (Ne.symm (gd i)))
      (fun t a _=>cap _ _ _ (B.am j a) (B.dm l) (Ne.symm (B.da l j a)))
      (fun a b=>Sσ _ _ (H.stage.rate a b)) (fun a b=>Sρ _ _ (br a b))
      deficit defAC defBC
    have ZZ t : (fun a=>Zρ t (AC a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) := by
      funext a
      refine Fin.addCases (motive:=fun a=>Zρ t (AC a)=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) a) ?_ ?_ a
      · intro a
        refine Fin.addCases (m:=(B.k i+1)+1) (n:=4) (motive:=fun a=>Zρ t (AC (Fin.castAdd 1 a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) (Fin.castAdd 1 a)) ?_ ?_ a
        · intro a;simp only [AC,entryJoin3_left,AA]
        · intro a;simp only [AC,entryJoin3_middle,BB]
      · intro a;simp only [AC,entryJoin3_right,CC]
    have RR t : (fun a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (Zρ t (AC a)))=
        entryJoin3 (RA t) (fun i=>RB t (Fin.cast bc.symm i)) (RC t) := by
      funext a
      have ht := congrFun (ZZ t) a
      rw [ht]
      refine Fin.addCases (motive:=fun a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t)
        (entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) a)=entryJoin3 (RA t) (fun i=>RB t (Fin.cast bc.symm i)) (RC t) a) ?_ ?_ a
      · intro a
        refine Fin.addCases (m:=(B.k i+1)+1) (n:=4) (motive:=fun a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t)
          (entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) (Fin.castAdd 1 a))=entryJoin3 (RA t) (fun i=>RB t (Fin.cast bc.symm i)) (RC t) (Fin.castAdd 1 a)) ?_ ?_ a
        · intro a;simp only [entryJoin3_left,RA]
        · intro a;simp only [entryJoin3_middle,RB]
      · intro a;simp only [entryJoin3_right,RC]
    obtain ⟨J,θ,θp,θm,θr,Pb⟩ := ret
    refine ⟨J,θ,θp,θm,?_,?_⟩
    · intro i j;simpa only [ZZ] using θr i j
    · intro t i;rw [weighted_projection_residual_commute,RR];exact Pb t i
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
  let Sτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let fr' := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  have zn w : dot (P.W0 w) z=0 := geom.2.1 _ (B.am j c1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c1)) w
  have zn' w : dot (P.W0 w) z'=0 := geom.2.1 _ (B.am j c2) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c2)) w
  have zn'' w : dot (P.W0 w) z''=0 := geom.2.1 _ (B.am j c3) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c3)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      rcases five_probe_index_cases l with rfl|rfl|rfl|rfl|rfl
      · exact (p j).Wval w
      · exact zn w
      · exact zn' w
      · exact zn'' w
      · exact en w) l
  have tailY u : dot z (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) c1
  have Xpos u : dot x (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr (fun t=>Zρ t (B.F u)) κ (fun _=>1) K 0 1 x (y u)
      (D.external_relative _ (B.fm u) (H.fdis u)) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      wL (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xL
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Sρ _ _ (yl u j))
  have Qpos a : dot q (y a)≤0 :=
    normalized_relative_pair_score_nonpositive _ Vr (fun t=>Zρ t (B.F a)) u (fun _=>1) K 0 1 q (y a)
      (QC.external_relative _ (B.fm a) (B.fa a j)) (fun _=>le_of_lt (rates.wp _)) (fun _=>by grind only)
      uz (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) (fun j=>Sρ _ _ (rates.ownMacroL j))
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Sρ _ _ (yl a j))
  have Gpos u : dot e (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D') (fun t=>Z t (B.F u)) gD _ _ K
      (fun _=>le_of_lt (gDp _)) gDz (P.iv _ (B.dm l)) (yl u)
      (fun t=>cap _ _ _ (B.dm l) (B.fm u) (B.df l u))
  let L : Fin 3→Fin (n+7)→R := Fin.cases x (Fin.cases q (fun _ : Fin 1=>e))
  let W : Fin 3→R := Fin.cases 1 (Fin.cases c (fun _ : Fin 1=>b))
  have RZ : coordinates L W=(fun _=>0) := by
    funext j;rw [awgn_coordinates_three]
    change 1*x j+c*q j+b*e j=0
    rw [Lean.Grind.Semiring.one_mul]
    exact ce j
  have wp a : 0<W a := Fin.cases (motive:=fun a=>0<W a) (by change (0:R)<1;grind only)
    (Fin.cases (motive:=fun a=>0<W a.succ) cp (fun _=>bp)) a
  have Lp a k : dot (L a) (y k)≤0 := Fin.cases (motive:=fun a=>dot (L a) (y k)≤0) (Xpos k)
    (Fin.cases (motive:=fun a=>dot (L a.succ) (y k)≤0) (Qpos k) (fun _=>Gpos k)) a
  have Ly a k : dot (L a) (y k)=0 := positive_dependency_polar_is_orthogonal L W wp RZ (y k) (fun a=>Lp a k) a
  have tailY' u : dot z' (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) c2
  have tailY'' u : dot z'' (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) c3
  have Hy a k : dot (Head a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y k)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY a k)
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      rcases five_probe_index_cases a with rfl|rfl|rfl|rfl|rfl
      · exact Ly 1 k
      · exact tailY k
      · exact tailY' k
      · exact tailY'' k
      · exact Ly 2 k) a
  have dim : (B.k i+1)+5+0=7 := by omega
  have out := prepared_single_merge_no_guards_terminalSevenResidual (d:=0) fr' ω v B.F y AC (by omega) allm alld B.fm Fd
    (fun i j=>Sτ _ _ (yl i j)) Head HV Hn Hy dim (fun i j=>Sτ _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>Sτ _ _ (P.iw D h)) (fun D h j=>Sτ _ _ (P.iv D h j)) θ θp θm θrate θprobe
  have eu : (1+f)-0=f+1 := by omega
  rw [eu] at out
  rcases out with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
  · exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,score⟩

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
