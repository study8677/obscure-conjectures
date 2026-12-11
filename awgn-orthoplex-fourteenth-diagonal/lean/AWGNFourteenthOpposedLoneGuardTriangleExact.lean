import AWGNCodimTwoThreeDivergenceRoutes
import AWGNFourteenthLastSecondaryTripleTerminalSevenResidual
import AWGNFourteenthLastThreePositiveTerminalSevenResidual
import AWGNFourteenthRankThreeOpposedTwoGuardPacket
import AWGNNestedSharpFromActualRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.calibrated_opposed_guard_triangle {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j₀ : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j₀ P y} {j : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>j)) (ji : j≠i) (jj : j≠j₀) (pair : B.k j=1)
    (l : Fin B.b) (qd : dot (P.cov j₀).pk.val (v (B.D l))=0)
    (Ωz : R0.Ω=0) (kz : (P.cov j).pk.weight=0) (tri : PositiveTripleCancellation R0.x (P.cov j).pk.val (v (B.D l)))
    (cInd : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D l))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    ∃ bc : B.k j+1=2,
      let c1 := (⟨0,B.kpos j⟩ : Fin (B.k j)).succ
      let Head := joinVectors (B.opposedProbes i j₀ (P.cov j₀).pk.val)
        (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.A j c1)) (fun _ : Fin 1=>v (B.D l))))
      let AC := entryJoin3 (B.opposedSites i j₀) (fun a=>B.A j (Fin.cast bc.symm a)) (fun _ : Fin 1=>B.D l)
      (∀ u,AC u∈base) ∧ Function.Injective AC ∧ CoordinateIndependent Head ∧
        (∀ a b,dot (P.W0 a) (Head b)=0) ∧
      ∃ τ : Nat→Nat,∃ _ts : StrictSteps τ,∃ θ : Nat→Fin ((((B.k i+1)+(B.k j₀+1))+2)+1)→R,
        (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
        (∀ i j,RealConverges (fun t=>s (τ t)*s (τ t)*
          zeroSelfDeficit (fun a=>Z (τ t) (AC a)) K i j*θ t j/θ t i) 0) ∧
        ∀ t i,dot (Head i) (orthogonalResidual (P.W (τ t)) (P.frame.2.2.2.2.2.2.2.1 (τ t))
          (coordinates (fun a=>Z (τ t) (AC a)) (θ t)))=0 := by
  classical
  let σ := R0.σ
  have ss := R0.ss
  let x := R0.x
  let D := R0.head
  have wL := Ωz ▸ R0.wL
  have xL := R0.xL
  have xG := R0.xG
  have xM := R0.mass
  rw [Ωz,AwgnFieldToolkit.zero_add] at xM
  obtain ⟨a,b₁,b₂,ap,bp₁,bp₂,eq⟩ := tri
  let c := b₁/a
  let b := b₂/a
  have cp : 0<c := (dual_positive_quantities_nonzero _ _ bp₁ ap).2.2.2
  have bp : 0<b := (dual_positive_quantities_nonzero _ _ bp₂ ap).2.2.2
  have ce (u : Fin (n+7)) : x u+c*(P.cov j).pk.val u+b*v (B.D l) u=0 := by
    have J := awgn_normalize_quad a b₁ b₂ 0 (x u) ((P.cov j).pk.val u) (v (B.D l) u) 0 ap
      (by rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero];exact eq u)
    dsimp [c,b]
    rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at J
    exact J
  let D' := B.D l
  let e := v D' 
  let A := B.opposedSites i j₀
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.opposedProbes i j₀ (P.cov j₀).pk.val
  let ρ := fun t=>σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (ss t) H.J
  let Sρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Sσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.α (σ t)
  let Cal := fun t=>H.Cal (σ t)
  let g := fun t=>H.g (σ t)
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
  have bc : B.k j+1=2 := by rw [pair]
  let idx : Fin (B.k j) := ⟨0,B.kpos j⟩
  let c1 := idx.succ
  let z := v (C c1)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  have vz_nz : ∃ j,z j≠0 := by
    apply Classical.byContradiction
    intro none
    let c : Fin (B.k j)→R := fun u=>if u=idx then 1 else 0
    have C0 l : finSum (fun u=>c u*v (C u.succ) l)=0 := by
      have zz : z l=0 := Classical.byContradiction (fun he=>none ⟨l,he⟩)
      have E : (fun u=>c u*v (C u.succ) l)=(fun _=>0) := by
        funext u
        by_cases he : u=idx
        · subst u;change c idx*z l=0;rw [zz,AwgnFieldToolkit.mul_zero]
        · simp only [c,he,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_zero]
    have impossible := B.tail_independent j c C0 idx
    simp only [c,ite_true] at impossible
    grind only
  have xnz : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have Z : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    change coordSize x=1 at xM
    rw [Z] at xM
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
    grind only
  have pos (x : Fin (n+7)→R) (xn : ∃ u,x u≠0) : 0<dot x x := by
    obtain ⟨u,nu⟩ := xn
    have h := AwgnFieldProjection.dot_self_nonneg x
    apply Classical.byContradiction
    intro e
    exact nu (AwgnFieldProjection.dot_self_eq_zero x (by grind only) u)
  have zp : 0<dot z z := pos z vz_nz
  have qz : dot q z=0 := (dot_comm _ _).trans ((p j).Aval c1)
  have Eq e : dot (E e) q=0 := H.pOther e j ji jj
  have Ez e : dot (E e) z=0 := by
    refine Fin.cases (motive:=fun e=>dot (E e) z=0) ?_ ?_ e
    · have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
        B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
        (fun _ : Fin 1=>⟨j,c1⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
      change dot (p j₀).val (v (B.A j c1))=0
      rw [dot_comm]
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j₀)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (E e.succ) z=0) ?_ ?_ e
      · intro a
        simpa only [E,z,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
          using B.ao i j (Ne.symm ji) a.succ c1
      · intro a
        simpa only [E,z,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
          using B.ao j₀ j (Ne.symm jj) a.succ c1
  have dis a w : C a≠A w := Fin.addCases (motive:=fun w=>C a≠A w)
    (fun w=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis j i ji a w)
    (fun w=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis j j₀ jj a w) w
  let gD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D') 0
  have gDz : RealConverges gD 0 := B.dz l ▸ P.iw _ (B.dm l)
  have gDp t : 0<gD t := compact_weight_positive _ _
  have Ee a : dot (E a) e=0 := Fin.cases (motive:=fun a=>dot (E a) e=0) qd
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) e=0)
      (fun a=>by simpa only [E,e,D',FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ l)
      (fun a=>by simpa only [E,e,D',FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j₀ a.succ l) a) a
  let QV : Fin 3→Fin (n+7)→R := Fin.cases q (Fin.cases z (fun _ : Fin 1=>e))
  let Head := joinVectors E QV
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (independent_interleaved_triple q z e cInd zp ((p j).Aval c1) (B.ed j c1 l))
    (fun i j=>Fin.cases (motive:=fun j=>dot (E i) (QV j)=0) (Eq i)
      (Fin.cases (motive:=fun j=>dot (E i) (QV j.succ)=0) (Ez i) (fun _=>Ee i)) j)
  have gd a : D'≠A a := Fin.addCases (motive:=fun u=>D'≠A u)
    (fun u=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da l i u)
    (fun u=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da l j₀ u) a
  let AC : Fin ((((B.k i+1)+(B.k j₀+1))+2)+1)→CentroidBlock m := entryJoin3 A (fun j=>C (Fin.cast bc.symm j)) (fun _ : Fin 1=>D')
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (Fin.addCases (m:=(B.k i+1)+(B.k j₀+1)) (n:=2) (motive:=fun w=>AC (Fin.castAdd 1 w)∈base)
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
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.van a)) (xG a)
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
    obtain ⟨C,C0,N,CL⟩ := H.cRoom ei a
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
  obtain ⟨J,θ,θp,θm,θrate,θprobe⟩ : ∃ J : Nat,∃ θ : Nat→Fin ((((B.k i+1)+(B.k j₀+1))+2)+1)→R,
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
    have ret := multistage_card_two_guard_exact_retune_from_actual_rates bc c1 rfl E q z e HV AA BB CC RA RB RC
      sρ κ g u I (fun t=>gD (ρ t)) K c b (-(dot x q)) (-(dot x e)) (-(dot q e)) cp bp
      (fun t=>H.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _)
      (fun _=>compact_weight_positive _ _) (fun _=>gDp _) gap α β Cal
      (fun t=>H.pos (σ t)) (fun t=>H.mass (σ t)) PC.ap PC.am cRoom
      (fun a b=>Sσ _ _ (H.cL a b))
      (fun b=>Sρ _ _ (rates.macroL b))
      (fun b=>Sρ _ _ (rates.rawScaledL c1 b))
      gRaw (fun b=>by
        rw [←rew b]
        have Eq t : coordinates (RA t) (α t)=G t := by
          unfold G U RA AA
          rw [weighted_projection_residual_commute]
        simpa only [Eq] using xG b)
      (Sρ _ _ (rates.fine c1))
      (fun a=>Sσ _ _ (H.room a)) (fun a=>Sρ _ _ (rates.scaleRoom a)) gR
      (fun t i j ne=>cap _ _ _ (H.mem i) (H.mem j) (fun eq=>ne (H.inj eq)))
      (fun t a b ne=>cap _ _ _ (B.am j a) (B.am j b) (fun eq=>ne (B.ai j eq)))
      (fun t a b=>cap _ _ _ (H.mem a) (B.am j b) (Ne.symm (dis b a)))
      (fun t i _=>cap _ _ _ (H.mem i) (B.dm l) (Ne.symm (gd i)))
      (fun t a _=>cap _ _ _ (B.am j a) (B.dm l) (Ne.symm (B.da l j a)))
      (fun a b=>Sσ _ _ (H.rate a b)) (fun a b=>Sρ _ _ (br a b))
      deficit defAC defBC
    have ZZ t : (fun a=>Zρ t (AC a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) := by
      funext a
      refine Fin.addCases (motive:=fun a=>Zρ t (AC a)=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) a) ?_ ?_ a
      · intro a
        refine Fin.addCases (m:=(B.k i+1)+(B.k j₀+1)) (n:=2) (motive:=fun a=>Zρ t (AC (Fin.castAdd 1 a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) (Fin.castAdd 1 a)) ?_ ?_ a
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
        refine Fin.addCases (m:=(B.k i+1)+(B.k j₀+1)) (n:=2) (motive:=fun a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t)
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
  have zn w : dot (P.W0 w) z=0 := geom.2.1 _ (B.am j c1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c1)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (P.W0 w) (QV l)=0) ((p j).Wval w)
        (Fin.cases (motive:=fun l=>dot (P.W0 w) (QV l.succ)=0) (zn w) (fun _=>en w)) l) l
  exact ⟨bc,allm,alld,HV,Hn,τ,ts,θ,θp,θm,θrate,θprobe⟩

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
