import AWGNPhysicalPairedGuardFamilyCalibratedRetune
import AWGNOneMacroHistorySolveSevenResidual
import AWGNNestedSharpFromActualRate
import AWGNPhysicalPairedGuardFamilyRetuneFromActualRates
import AWGNTwoHistoryCompactAlignment
import AWGNFourteenthLowSomeGuardsInitialActivation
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
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_secondary_mixed_guards_with_any_spares_pair_terminal {m n f h zc b eb : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} 
    {i j : Fin B.q} (rank : B.k i+B.k j+zc+b+eb=6) (pair : B.k j=1) {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin b→Fin B.b)
    (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (kz : (P.cov j).pk.weight=0)
    (c : R) (cp : 0<c) (gC : Fin b→R) (bp : ∀ k,0<gC k)
    (ce : ∀ u,O.val u+c*(P.cov j).pk.val u+coordinates (fun k=>v (B.D (l k))) gC u=0)
    (cInd : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (l k)))))
    (l' : Fin eb→Fin B.b) (l'i : Function.Injective l')
    (dk : ∀ u k,d u≠l' k) (lk : ∀ u k,l u≠l' k)
    (dkOr : ∀ u k,dot (v (B.D (d u))) (v (B.D (l' k)))=0)
    (lkOr : ∀ u k,dot (v (B.D (l u))) (v (B.D (l' k)))=0)
    (qk : ∀ k,dot (P.cov j).pk.val (v (B.D (l' k)))=0)
    (qy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (gy : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let x := O.val
  let D := O.block
  have wL := oz ▸ O.limW
  have xL := O.limV
  have xG := O.global
  have xM : coordSize x=1 := by have h:=O.mass;rw [oz,AwgnFieldToolkit.zero_add] at h;exact h
  let D' := fun k=>B.D (l k)
  let e := fun k=>v (D' k) 
  let A := B.activatesSomeSites i d
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.activatesSomeProbes i d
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
  have Eq e : dot (E e) q=0 := H.pJ e
  have Ez e : dot (E e) z=0 := H.pTail e c1
  let gD := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (D' k)) 0
  have gDz k : RealConverges (fun t=>gD t k) 0 := B.dz (l k) ▸ P.iw _ (B.dm (l k))
  have gDp t k : 0<gD t k := compact_weight_positive _ _
  have Ee a k : dot (E a) (e k)=0 := H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k)
  let BQ : Fin 2→Fin (n+7)→R := Fin.cases q (fun _=>z)
  let QV := joinVectors BQ e
  let Head := joinVectors E QV
  have bq0 a k : dot (E a) (BQ k)=0 := Fin.cases (motive:=fun k=>dot (E a) (BQ k)=0) (Eq a) (fun _=>Ez a) k
  have QVI : CoordinateIndependent QV := by
    let V0 : Fin (b+1)→Fin (n+7)→R := Fin.cases q e
    let ZV := joinVectors (fun _ : Fin 1=>z) V0
    have h a : dot z (V0 a)=0 := Fin.cases (motive:=fun a=>dot z (V0 a)=0)
      ((p j).Aval c1) (fun a=>B.ed j c1 (l a)) a
    have zi : CoordinateIndependent ZV := AwgnFieldProjection.independent_orthogonal_join _ _
      (one_row_independent_of_positive z zp) cInd (fun _ a=>h a)
    let eq : 1+(b+1)=2+b := by omega
    let pack (k : Fin (2+b)) : Fin (1+(b+1)) := Fin.addCases
      (Fin.cases (Fin.natAdd 1 (0:Fin (b+1))) (fun _ : Fin 1=>Fin.castAdd (b+1) (0:Fin 1)))
      (fun j=>Fin.natAdd 1 j.succ) k
    have pu : pack (Fin.castAdd b (0:Fin 2))=Fin.natAdd 1 (0:Fin (b+1)) := by
      unfold pack;rw [Fin.addCases_left];rfl
    have pv : pack (Fin.castAdd b (1:Fin 2))=Fin.castAdd (b+1) (0:Fin 1) := by
      unfold pack;rw [Fin.addCases_left];rfl
    have pr j : pack (Fin.natAdd 2 j)=Fin.natAdd 1 j.succ := Fin.addCases_right j
    have pi : Function.Injective pack := by
      intro a t p
      have H := congrArg Fin.val p
      revert H
      refine Fin.addCases (motive:=fun a=>(pack a).val=(pack t).val→a=t) ?_ ?_ a
      · intro a
        refine Fin.addCases (motive:=fun t=>(pack (Fin.castAdd b a)).val=(pack t).val→Fin.castAdd b a=t) ?_ ?_ t
        · intro t
          have all : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
          rcases all a with rfl|rfl <;> rcases all t with rfl|rfl
          all_goals first | exact fun _=>rfl | (intro e;rw [pu,pv] at e; exact Nat.noConfusion e) | (intro e;rw [pv,pu] at e; exact Nat.noConfusion e)
        · intro t h
          have all : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
          rcases all a with rfl|rfl
          · rw [pu,pr] at h;change 1=1+(t.val+1) at h;omega
          · rw [pv,pr] at h;change 0=1+(t.val+1) at h;omega
      · intro a
        refine Fin.addCases (motive:=fun t=>(pack (Fin.natAdd 2 a)).val=(pack t).val→Fin.natAdd 2 a=t) ?_ ?_ t
        · intro t h
          have all : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
          rcases all t with rfl|rfl
          · rw [pr,pu] at h;change 1+(a.val+1)=1 at h;omega
          · rw [pr,pv] at h;change 1+(a.val+1)=0 at h;omega
        · intro t h
          rw [pr,pr] at h
          change 1+(a.val+1)=1+(t.val+1) at h
          exact congrArg (Fin.natAdd 2) (Fin.ext (by omega))
    have row : (fun j=>ZV (pack j))=QV := by
      funext j
      refine Fin.addCases (motive:=fun j=>ZV (pack j)=QV j) ?_ ?_ j
      · intro j
        have all : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
        rcases all j with rfl|rfl
        · rw [pu];simp only [ZV,V0,QV,BQ,joinVectors,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero]
        · rw [pv];simp only [ZV,QV,BQ,joinVectors,Fin.addCases_left]
          rfl
      · intro j
        rw [pr];simp only [ZV,V0,QV,joinVectors,Fin.addCases_right,Fin.cases_succ]
    rw [←row]
    exact independent_injective_owner_subframe ZV zi pack (fun _ _ h=>pi h)
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd QVI
    (fun i j=>Fin.addCases (motive:=fun j=>dot (E i) (QV j)=0)
      (fun k=>by simpa only [QV,joinVectors,Fin.addCases_left] using bq0 i k)
      (fun k=>by simpa only [QV,joinVectors,Fin.addCases_right] using Ee i k) j)
  have dis a w : C a≠A w := H.jdis a w
  have gd k a : D' k≠A a := H.ddis (l k) (fun u=>dl u k) a
  let AC : Fin ((((B.k i+1)+zc)+2)+b)→CentroidBlock m := entryJoin3 A (fun j=>C (Fin.cast bc.symm j)) D'
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (Fin.addCases (m:=(B.k i+1)+zc) (n:=2) (motive:=fun w=>AC (Fin.castAdd b w)∈base)
      (fun w=>by simpa only [AC,entryJoin3_left] using H.mem w)
      (fun w=>by simpa only [AC,entryJoin3_middle] using B.am j (Fin.cast bc.symm w)))
    (fun k=>by simpa only [AC,entryJoin3_right] using B.dm (l k)) w
  have alld : Function.Injective AC := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint A (fun j=>C (Fin.cast bc.symm j)) H.inj
      (fun a b eq=>Fin.ext (congrArg (fun u : Fin (B.k j+1)=>u.val) (B.ai j eq)))
      (fun a b=>Ne.symm (dis _ a))) (fun _ _ h=>li (B.di h))
    (fun a k=>Fin.addCases (motive:=fun a=>Fin.addCases A (fun j=>C (Fin.cast bc.symm j)) a≠D' k)
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (gd k u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da (l k) j (Fin.cast bc.symm u))) a)
  have Fd k w : B.F k≠AC w := Fin.addCases (motive:=fun w=>B.F k≠AC w)
    (Fin.addCases (m:=(B.k i+1)+zc) (n:=2) (motive:=fun w=>B.F k≠AC (Fin.castAdd b w))
      (fun w=>by simpa only [AC,entryJoin3_left] using H.fdis k w)
      (fun w=>by simpa only [AC,entryJoin3_middle] using B.fa k j (Fin.cast bc.symm w)))
    (fun u=>by simpa only [AC,entryJoin3_right] using Ne.symm (B.df (l u) k)) w
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.stage.small a)) (xG a)
  have rew l : x l= -(c*q l+coordinates e gC l) := by have ee:=ce l;grind only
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
  have defAC k := nested_fine_macro_deficit_limit U (fun t=>Zρ t (D' k)) Pr (fun t=>Zρ t (D' k)) κ (fun t=>gD (ρ t) k) K x (e k)
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (gDp _ k)) wL (Sρ _ _ (gDz k))
    xL (fun j=>Sρ _ _ (P.iv _ (B.dm (l k)) j)) (D.external_relative (D' k) (B.dm (l k)) (gd k))
  have defBC k := nested_fine_macro_deficit_limit V (fun t=>Zρ t (D' k)) Vr (fun t=>Zρ t (D' k)) u (fun t=>gD (ρ t) k) K q (e k)
    (fun _=>le_of_lt (rates.wp _)) (fun _=>le_of_lt (gDp _ k)) uz (Sρ _ _ (gDz k))
    (fun j=>Sρ _ _ (rates.ownMacroL j)) (fun j=>Sρ _ _ (P.iv _ (B.dm (l k)) j))
    (QC.external_relative (D' k) (B.dm (l k)) (B.da (l k) j))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have en k w : dot (P.W0 w) (e k)=0 := geom.2.1 _ (B.dm (l k)) _ _ (fun _=>le_of_lt (gDp _ k))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (l k))) w
  let cap := P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have defCC k l' (ne : k≠l') := nested_fine_macro_deficit_limit (fun t=>Zρ t (D' k)) (fun t=>Zρ t (D' l'))
    (fun t=>Zρ t (D' k)) (fun t=>Zρ t (D' l')) (fun t=>gD (ρ t) k) (fun t=>gD (ρ t) l') K (e k) (e l')
    (fun _=>le_of_lt (gDp _ k)) (fun _=>le_of_lt (gDp _ l')) (Sρ _ _ (gDz k)) (Sρ _ _ (gDz l'))
    (fun j=>Sρ _ _ (P.iv _ (B.dm (l k)) j)) (fun j=>Sρ _ _ (P.iv _ (B.dm (l l')) j))
    ⟨(fun t=>cap _ _ _ (B.dm (l k)) (B.dm (l l')) (fun h=>ne (li (B.di h)))),(fun _=>0),(fun _=>0),
      (fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),limit_const 0,limit_const 0,
      (fun t=>by unfold realAbs;split <;> grind only)⟩
  have gR k : RealConverges (fun t=>sρ t/gD (ρ t) k) 0 := by
    have eq t : s t/gD t k=s t*centroidRawProfile (Z t (D' k)) := by
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t (D' k)) 0
      change gD t k*centroidRawProfile (Z t (D' k))=1 at H
      have Y := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show gD t k≠0 by have T:=gDp t k;grind only)
      have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show gD t k≠0 by have T:=gDp t k;grind only)
      have S := congrArg (fun x:R=>x*(1/gD t k)) H
      grind only
    have L : RealConverges (fun t=>s t/gD t k) 0 := by simpa only [eq] using P.frame.1 _ (B.dm (l k))
    exact Sρ _ _ L
  have gRaw k := raw_normal_compact_limit_preserved Wρ P.W0 fr.2.2.2.2.2.2.2.1 geom.1
    (fun i j=>Sρ _ _ (P.WL i j)) (fun t=>Zρ t (D' k)) (fun t=>gD (ρ t) k) (e k) (en k) (fun j=>Sρ _ _ (P.iv _ (B.dm (l k)) j))
  obtain ⟨J,θ,θp,θm,θrate,θprobe,gh,CF,ghp,van,sr,croom,calL⟩ : ∃ J : Nat,∃ θ : Nat→Fin ((((B.k i+1)+zc)+2)+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>sρ (t+J)*sρ (t+J)*
        zeroSelfDeficit (fun a=>Zρ (t+J) (AC a)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (Head i) (orthogonalResidual (Wρ (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun a=>Zρ (t+J) (AC a)) (θ t)))=0) ∧
      ∃ gh : Nat→R,∃ CF : Nat→Fin ((B.k i+zc)+(2+b))→Fin ((((B.k i+1)+zc)+2)+b)→R,
        (∀ t,0<gh t) ∧
        (∀ j,RealConverges (fun t=>gh t*orthogonalResidual (Wρ (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
          (coordinates (fun a=>Zρ (t+J) (AC a)) (θ t)) j) 0) ∧
        (∀ i,RealConverges (fun t=>sρ (t+J)/(gh t*θ t i)) 0) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (CF t i j/(gh t*θ t j))≤M) ∧
        ∀ i j,RealConverges (fun t=>coordinates (fun a=>orthogonalResidual (Wρ (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
          (Zρ (t+J) (AC a))) (CF t i) j) (Head i j) := by
    let CC := fun t k=>Zρ t (D' k)
    let AA := fun t a=>Zρ t (A a)
    let BB := fun t a=>Zρ t (C a)
    let RA := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (AA t a)
    let RB := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (BB t a)
    let RC := fun t a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (CC t a)
    let B2 := fun t i=>BB t (Fin.cast bc.symm i)
    let R2 := fun t i=>RB t (Fin.cast bc.symm i)
    let w2 := fun t i=>β t (Fin.cast bc.symm i)
    have ix : Fin.cast bc.symm (1:Fin 2)=c1 := Fin.ext rfl
    have CE t : coordinates (B2 t) (w2 t)=coordinates (BB t) (β t) := by
      funext j
      exact finSum_cast_real bc.symm (fun i=>β t i*BB t i j)
    have RE t : coordinates (R2 t) (w2 t)=coordinates (RB t) (β t) := by
      funext j
      exact finSum_cast_real bc.symm (fun i=>β t i*RB t i j)
    have eq0 t : coordinates (RA t) (α t)=G t := by
      unfold G U RA AA
      rw [weighted_projection_residual_commute]
    have capb t (a b : Fin 2) (ne : a≠b) := cap (ρ t) _ _ (B.am j (Fin.cast bc.symm a)) (B.am j (Fin.cast bc.symm b))
      (fun e=>ne (Fin.ext (congrArg (fun i : Fin (B.k j+1)=>i.val) (B.ai j e))))
    have eb2 (a b : Fin 2) : RealConverges (fun t=>sρ t*sρ t*zeroSelfDeficit (B2 t) K a b*w2 t b/w2 t a) 0 := by
      have E t : zeroSelfDeficit (B2 t) K a b=zeroSelfDeficit (BB t) K (Fin.cast bc.symm a) (Fin.cast bc.symm b) := by
        by_cases h:a=b
        · subst b;simp [zeroSelfDeficit]
        · have ne : Fin.cast bc.symm a≠Fin.cast bc.symm b := fun e=>h (Fin.ext (congrArg (fun i : Fin (B.k j+1)=>i.val) e))
          simp only [zeroSelfDeficit,h,ne,ite_false,B2]
      simpa only [E,sρ,BB,C,w2,β,PC,SimplexCompactCovering.rebase,Zρ] using Sρ _ _ (br (Fin.cast bc.symm a) (Fin.cast bc.symm b))
    have ret := multistage_paired_guard_family_calibrated_retune_from_actual_rates E q z e HV AA B2 CC RA R2 RC
      sρ κ g u I (fun t=>gD (ρ t)) K c (-(dot x q)) gC (fun k=> -(dot x (e k))) (fun k=> -(dot q (e k)))
      (fun k j=> -(dot (e k) (e j))) cp bp (fun t=>sp (ρ t))
      (fun t=>H.stage.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _)
      (fun _=>compact_weight_positive _ _) (fun _ k=>gDp _ k) gap α w2 Cal
      (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) (fun _ _=>PC.ap _ _)
      (fun t=>(finSum_cast_real bc.symm (β t)).trans (PC.am t)) cRoom
      (fun a b=>Sσ _ _ (H.stage.cL a b))
      (fun b=>by simpa only [RE,β,RB,BB,C,Zρ,Wρ,fr,PC,SimplexCompactCovering.rebase] using Sρ _ _ (rates.macroL b))
      (fun b=>by simpa only [R2,ix,RB,BB,C,Zρ,Wρ,fr] using Sρ _ _ (rates.rawScaledL c1 b))
      gRaw (fun b=>by
        have h : RealConverges (fun t=>κ t*G t b) (x b) := xG b
        rw [rew b] at h
        have eq : (fun t=>κ t*coordinates (RA t) (α t) b)=(fun t=>κ t*G t b) :=
          funext (fun t=>congrArg (fun z:R=>κ t*z) (congrFun (eq0 t) b))
        rw [eq]
        exact h)
      (by simpa only [w2,ix,β,PC,SimplexCompactCovering.rebase] using Sρ _ _ (rates.fine c1))
      (fun a=>Sσ _ _ (H.stage.sr a)) (fun a=>Sρ _ _ (rates.scaleRoom (Fin.cast bc.symm a))) gR
      (fun t a b ne=>cap _ _ _ (H.mem a) (H.mem b) (fun e=>ne (H.inj e))) capb
      (fun t a b=>cap _ _ _ (H.mem a) (B.am j (Fin.cast bc.symm b)) (Ne.symm (dis _ _)))
      (fun t a k=>cap _ _ _ (H.mem a) (B.dm (l k)) (Ne.symm (gd _ _)))
      (fun t a k=>cap _ _ _ (B.am j (Fin.cast bc.symm a)) (B.dm (l k)) (Ne.symm (B.da (l k) j _)))
      (fun t k j ne=>cap _ _ _ (B.dm (l k)) (B.dm (l j)) (fun h=>ne (li (B.di h))))
      (fun a b=>Sσ _ _ (H.stage.rate a b)) eb2
      (by simpa only [CE,AA,α,U,BB,V] using deficit)
      (fun k=>by simpa only [AA,α,U,CC] using defAC k)
      (fun k=>by simpa only [CE,BB,V,CC] using defBC k)
      (fun k j ne=>defCC k j ne)
    have ZZ t : (fun a=>Zρ t (AC a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) := by
      funext a
      refine Fin.addCases (motive:=fun a=>Zρ t (AC a)=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) a) ?_ ?_ a
      · intro a
        refine Fin.addCases (m:=(B.k i+1)+zc) (n:=2) (motive:=fun a=>Zρ t (AC (Fin.castAdd b a))=entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) (Fin.castAdd b a)) ?_ ?_ a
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
        refine Fin.addCases (m:=(B.k i+1)+zc) (n:=2) (motive:=fun a=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t)
          (entryJoin3 (AA t) (fun i=>BB t (Fin.cast bc.symm i)) (CC t) (Fin.castAdd b a))=entryJoin3 (RA t) (fun i=>RB t (Fin.cast bc.symm i)) (RC t) (Fin.castAdd b a)) ?_ ?_ a
        · intro a;simp only [entryJoin3_left,RA]
        · intro a;simp only [entryJoin3_middle,RB]
      · intro a;simp only [entryJoin3_right,RC]
    obtain ⟨J,θ,θp,θm,θr,Pb,gh,CF,ghp,van,sr,room,calL⟩ := ret
    refine ⟨J,θ,θp,θm,?_,?_,gh,CF,ghp,?_,sr,room,?_⟩
    · intro i j;simpa only [ZZ] using θr i j
    · intro t i;rw [weighted_projection_residual_commute,RR];exact Pb t i
    · intro j
      have eq t : orthogonalResidual (Wρ (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
          (coordinates (fun a=>Zρ (t+J) (AC a)) (θ t))=
          coordinates (entryJoin3 (RA (t+J)) (R2 (t+J)) (RC (t+J))) (θ t) := by
        rw [weighted_projection_residual_commute,RR]
      simpa only [eq] using van j
    · intro i j
      simpa only [RR,Head,QV,BQ] using calL i j
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
  have zn w : dot (P.W0 w) z=0 := geom.2.1 _ (B.am j c1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c1)) w
  have Hn w k : dot (P.W0 w) (Head k)=0 := Fin.addCases (motive:=fun k=>dot (P.W0 w) (Head k)=0)
    (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w k)
    (fun k=>by
      simp only [Head,QV,joinVectors,Fin.addCases_right]
      refine Fin.addCases (motive:=fun k=>dot (P.W0 w) (Fin.addCases (motive:=fun _=>Fin (n+7)→R) BQ e k)=0) ?_ ?_ k
      · intro k;simp only [Fin.addCases_left]
        exact Fin.cases (motive:=fun k=>dot (P.W0 w) (BQ k)=0) ((p j).Wval w) (fun _=>zn w) k
      · intro k;simpa only [Fin.addCases_right] using en k w) k
  have tailY u : dot z (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>cap _ _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) c1
  have H_y a t : dot (Head a) (y t)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y t)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY a t)
    (fun a=>by
      simp only [Head,QV,joinVectors,Fin.addCases_right]
      refine Fin.addCases (motive:=fun a=>dot (Fin.addCases (motive:=fun _=>Fin (n+7)→R) BQ e a) (y t)=0) ?_ ?_ a
      · intro a;simp only [Fin.addCases_left]
        exact Fin.cases (motive:=fun a=>dot (BQ a) (y t)=0) (qy t) (fun _=>tailY t) a
      · intro a;simpa only [Fin.addCases_right] using gy a t) a
  let S := fun u=>v (B.D (l' u))
  have H_k a k : dot (Head a) (S k)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (S k)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pD (l' k) (fun u=>dk u k) a (fun u=>dkOr u k))
    (fun a=>by
      simp only [Head,QV,joinVectors,Fin.addCases_right]
      refine Fin.addCases (motive:=fun a=>dot (Fin.addCases (motive:=fun _=>Fin (n+7)→R) BQ e a) (S k)=0) ?_ ?_ a
      · intro a;simp only [Fin.addCases_left]
        exact Fin.cases (motive:=fun a=>dot (BQ a) (S k)=0) (qk k) (fun _=>B.ed j c1 (l' k)) a
      · intro a;simpa only [Fin.addCases_right] using lkOr a k) a
  have da k k' : B.D (l' k)≠AC k' := by
    refine Fin.addCases (motive:=fun a=>B.D (l' k)≠AC a) ?_ ?_ k'
    · intro a
      refine Fin.addCases (motive:=fun a=>B.D (l' k)≠AC (Fin.castAdd b a)) ?_ ?_ a
      · intro a;simpa only [AC,entryJoin3_left] using H.ddis (l' k) (fun u=>dk u k) a
      · intro a;simpa only [AC,entryJoin3_middle] using B.da (l' k) j (Fin.cast bc.symm a)
    · intro a
      simpa only [AC,entryJoin3_right,D'] using (fun h=>lk a k (B.di h.symm) : B.D (l' k)≠B.D (l a))
  let V := fun k=>B.D (l' k)
  have VI : CoordinateIndependent (fun k=>v (V k)) :=
    independent_injective_owner_subframe _ B.dd l' (fun _ _ h=>l'i h)
  have hist a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>θ t a) (fun t=>θ t b)
      (fun t=>K-dot (Z (τ t) (AC a)) (Z (τ t) (AC b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>θp t a) (fun t=>θp t b)
    simpa only [zeroSelfDeficit,ne,ite_false] using θrate a b
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame AC Head :=
    ⟨τ,ts,θ,θp,θm,θrate,θprobe,gh,ghp,van,sr,(fun a b ne=>Or.inr (hist a b ne)),CF,calL,croom⟩
  have dim : ((B.k i+zc)+(2+b))+0+eb=7 := by omega
  let state : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame ω v B.F y 0 eb :=
    ⟨_,(B.k i+zc)+(2+b),dim,AC,Head,V,(by omega),allm,alld,Fd,(fun k=>B.dm (l' k)),
      (fun _ _ h=>l'i (B.di h)),da,(fun k=>B.df (l' k)),(fun k=>B.dz (l' k)),HV,Hn,H_k,H_y,VI,
      (fun i j ne=>B.doff (l' i) (l' j) (fun h=>ne (l'i h))),step⟩
  simpa only [show 1+f-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl eb state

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
