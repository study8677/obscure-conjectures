import AWGNTenthAfterLowOneGuardFullPositive
import AWGNSecondRetuneFromActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 42000000 in
theorem TenthLowFamilyLabels.opposed_macros_one_guard_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    (B : TenthLowFamilyLabels (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=1) (small : h≤6)
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrame (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j) (d : Fin B.b)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+5)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminal base Z B.F (f+h-5) := by
  classical
  obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r rp opp K0 sp y yl
  let A := B.opposedSites i j
  let D := B.D d
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let E := B.opposedProbes i j (p j).val
  let V : Fin 1→Fin (n+5)→R := fun _=>v D
  let wD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have vDL : RealConverges wD 0 := B.dz d ▸ P.iw _ (B.dm d)
  have dm u : D≠A u := Fin.addCases (motive:=fun u=>D≠A u)
    (fun l=>by simpa only [A,TenthLowFamilyLabels.opposedSites,Fin.addCases_left] using B.da d i l)
    (fun l=>by simpa only [A,TenthLowFamilyLabels.opposedSites,Fin.addCases_right] using B.da d j l) u
  have pq a (wz : (p a).weight=0) : dot (p a).val (v D)≤0 := by
    let U := fun t=>coordinates (fun u=>Z t (B.A a u)) ((p a).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p a).p u)) ((p a).h t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t D) q wD K 0 0 (p a).val (v D)
      (covering_simplex_external_relative (p a) D (B.dm d) (B.da d a))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wz ▸ (p a).weightL) vDL (by rw [AwgnFieldToolkit.zero_mul]) (p a).valL (P.iv _ (B.dm d))
  have jD : dot (p j).val (v D)=0 := by
    have X : (p i).val=(fun a=>(-r)*(p j).val a) := by funext a;have E:=opp a;grind only
    have Y := pq i iz
    rw [X,dot_scale_left_real] at Y
    have Y' : r*(-dot (p j).val (v D))≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (p j).val (v D))=(-r)*dot (p j).val (v D) from by grind only]
    have T := positive_scale_le_cancel rp Y'
    have L := pq j jz
    grind only
  have E_D l : dot (E l) (v D)=0 := by
    refine Fin.cases (motive:=fun l=>dot (E l) (v D)=0) jD ?_ l
    intro l
    refine Fin.addCases (motive:=fun l=>dot (E l.succ) (v D)=0) ?_ ?_ l
    · intro u;simpa only [E,TenthLowFamilyLabels.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i u.succ d
    · intro u;simpa only [E,TenthLowFamilyLabels.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j u.succ d
  have Vn : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=d then 1 else 0
    have Z l : finSum (fun u=>c u*v (B.D u) l)=0 := by
      have H : (fun u=>c u*v (B.D u) l)=(fun _=>0) := by
        funext u;by_cases e : u=d
        · subst u;have e : v D l=0 := Classical.byContradiction (fun h=>no ⟨l,h⟩)
          change c d*v D l=0;rw [e,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c Z d
    simp only [c,ite_true] at E
    grind only
  have VD : 0<dot (v D) (v D) := by
    obtain ⟨a,hn⟩ := Vn
    have H := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    exact hn (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have VI : CoordinateIndependent V := one_row_independent_of_positive _ VD
  let τ := fun t=>t+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) H.J
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frame := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frame.2.2.2.2.2.2.2.1 P.o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,PB,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Lτ _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) frame A H.mem (fun _ _ h=>H.inj h) o loc oi po co oh H.α H.pos H.mass H.rate
      E v ω H.probe (fun D h=>Lτ _ _ (P.iw D h)) (fun D h a=>Lτ _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Lσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.α (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (A u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (PB.p u)) (PB.hp t) (U t)
  let Pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t)) (U t)
  have PrE : Pr=Pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  have wl : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xl u : RealConverges (fun t=>w t*Pr t u) (x u) := by dsimp only [w];rw [PrE];exact xL u
  let Head := joinVectors P.W0 E
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 H.pInd H.pW
  have WD a : dot (P.W0 a) (v D)=0 := geo.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have yn a b : dot (Head a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y b)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using geo.2.2 _ (B.fm b) _ (yl b) a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using H.pY a b) a
  have xn a : dot (Head a) x=0 := Fin.addCases (motive:=fun a=>dot (Head a) x=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using xE a) a
  have vn a b : dot (Head a) (V b)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (V b)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left,V] using WD a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right,V] using E_D a) a
  have vY a b : dot (V a) (y b)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (B.F b)) wD _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) vDL (P.iv _ (B.dm d)) (yl b)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm d) (B.fm b) (B.df d b))
  let e := B.k i+B.k j
  let budget := 5-(e+2)
  have count := B.two_tail_count hq i j ij
  have hc := B.height_count
  have de : (e+1)+budget+1=5 := by dsimp [e,budget];omega
  have key : (1+f)-budget=f+h-5 := by dsimp [e,budget];omega
  rcases one_macro_after_blend_terminal_or_support de Wρ Head Hi Zρ P.o good sρ K P.S A B.F B.fm H.fdis
      α PB V VI (fun i j h=>False.elim (h (Subsingleton.elim i j))) x Ω y xM xn yn vn
      (fun _=>pol _ (B.dm d) dm (B.dz d)) vY (fun i j=>Lρ _ _ (yl i j)) wl xl with a|b|⟨z,c,c0,rep,⟨k,kp⟩,_,oy⟩
  · rw [←key]
    exact Or.inl ⟨⟨ρ,rs,_,A,by omega,H.mem,H.fdis,α,(fun t u=>le_of_lt (H.pos (σ t) u)),(fun t=>H.mass (σ t)),a⟩⟩
  · rw [←key]
    exact Or.inr ⟨ρ,rs,b⟩
  · let T := joinVectors E V
    have TI : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd VI (fun a _=>E_D a)
    have TW a b : dot (P.W0 a) (T b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (T b)=0)
      (fun b=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pW a b)
      (fun b=>by simpa only [T,joinVectors,Fin.addCases_right,V] using WD a) b
    have TY a b : dot (T a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (T a) (y b)=0)
      (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by rw [Subsingleton.elim a k];simpa only [T,joinVectors,Fin.addCases_right] using oy k kp b) a
    let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
    have XG u : RealConverges (fun t=>w t*G t u) (x u) := by dsimp only [w];rw [PrE];exact xG u
    have xnz : ∃ a,x a≠0 := by
      apply Classical.byContradiction
      intro no
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
      rw [E,z] at xM
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
      grind only
    obtain ⟨l,nl⟩ := xnz
    let g := fun t=>H.g (σ t)
    have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t l) g w (x l) nl
      (fun _=>compact_weight_positive _ _) (Lσ _ _ (H.van l)) (XG l)
    let α' := fun t=>H.Cal (σ t)
    have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (α' t ei a/(g t*α t a))≤C := by
      obtain ⟨C,C0,N,CL⟩ := H.cRoom ei a
      exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    let D1 : Fin 1→CentroidBlock m := fun _=>D
    let All := Fin.addCases (motive:=fun _=>CentroidBlock m) A D1
    have allm l : All l∈base := Fin.addCases (motive:=fun l=>All l∈base)
      (fun l=>by simpa only [All,Fin.addCases_left] using H.mem l)
      (fun l=>by simpa only [All,Fin.addCases_right,D1] using B.dm d) l
    have alli : Function.Injective All := fin_join_injective_disjoint A D1 H.inj
      (fun _ _ _=>Subsingleton.elim _ _) (fun i _=>Ne.symm (dm i))
    have allf i l : B.F i≠All l := Fin.addCases (motive:=fun l=>B.F i≠All l)
      (fun l=>by simpa only [All,Fin.addCases_left] using H.fdis i l)
      (fun l=>by simpa only [All,Fin.addCases_right,D1] using Ne.symm (B.df d i)) l
    have deficit := nested_fine_macro_deficit_limit U (fun t=>Zρ t D) Pr (fun t=>Zρ t D)
      w (fun t=>wD (ρ t)) K x (v D)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (z ▸ wl) (Lρ _ _ vDL) xl (fun a=>Lρ _ _ (P.iv _ (B.dm d) a)) (PB.external_relative D (B.dm d) dm)
    obtain ⟨J,θ,θp,θm,θrate,θprobe⟩ := multistage_regular_exact_retune_from_actual_rates Wρ P.W0 geo.1
      (fun i j=>Lρ _ _ (P.WL i j)) E V TI TW Zρ P.o good A D1 allm alli sρ w g K P.H P.Q P.S P.G
      fr (fun t=>sp (ρ t)) (fun t=>H.gp (σ t)) (fun _=>compact_weight_positive _ _) gap α α'
      (fun t=>H.pos (σ t)) (fun t=>H.mass (σ t)) cRoom x c (fun _=> -(dot x (v D)))
      (fun a=>by rw [Subsingleton.elim a k];exact kp) rep
      (fun i j=>Lσ _ _ (H.cL i j)) (fun _ j=>Lρ _ _ (P.iv _ (B.dm d) j)) (fun _=>Lρ _ _ vDL) XG
      (fun _=>deficit) (fun i=>Lσ _ _ (H.room i)) (fun i j=>Lσ _ _ (H.rate i j))
    let η := fun t=>t+J
    have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
    let ψ := fun t=>ρ (η t)
    have ps := strict_steps_compose_sequences ρ η rs es
    let LL := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H ψ ps
    let fp := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ψ ps P.frame
    have dim : ((e+1)+1)+budget=5 := by omega
    have result := prepared_single_merge_no_guards_terminal fp ω v B.F y All (by omega) allm alli B.fm allf
      (fun i j=>LL _ _ (yl i j)) T TI TW TY dim (fun i j=>LL _ _ (P.WL i j)) (fun t=>sp (ψ t))
      (fun D h=>LL _ _ (P.iw D h)) (fun D h j=>LL _ _ (P.iv D h j)) θ θp θm θrate θprobe
    rw [key] at result
    rcases result with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
    · exact Or.inl ⟨⟨fun t=>ψ (out.σ t),strict_steps_compose_sequences ψ out.σ ps out.ss,
        out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
    · exact Or.inr ⟨fun t=>ψ (δ t),strict_steps_compose_sequences ψ δ ps ds,score⟩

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
