import AWGNFourteenthLastThreePositiveTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 56000000 in
theorem history_prepared_single_spare_terminalSevenResidual {m n f a h budget : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q S G : R) (frame0 : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (M : Fin a→CentroidBlock m) (apos : 0<a) (Mm : ∀ i,M i∈base) (Mi : Function.Injective M)
    (D : CentroidBlock m) (dm0 : D∈base) (dm : ∀ i,D≠M i) (dz : ω D=0)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈base) (Fd : ∀ i j,F i≠M j) (df : ∀ i,D≠F i)
    (E : Fin h→Fin (n+7)→R) (EI : CoordinateIndependent E)
    (ew : ∀ i j,dot (W0 i) (E j)=0)
    (E_D : ∀ i,dot (E i) (v D)=0) (VI : CoordinateIndependent (fun _ : Fin 1=>v D))
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (ey : ∀ i j,dot (E i) (y j)=0)
    (sp : ∀ t,0<s t) (dim0 : h+budget+1=7)
    (τ : Nat→Nat) (ts : StrictSteps τ) (α0 : Nat→Fin a→R)
    (αp0 : ∀ t i,0<α0 t i) (αm0 : ∀ t,finSum (α0 t)=1)
    (αrate0 : ∀ i j,RealConverges (fun t=>s (τ t)*s (τ t)*zeroSelfDeficit
      (fun k=>Z (τ t) (M k)) K i j*α0 t j/α0 t i) 0)
    (αprobe0 : ∀ t i,dot (E i) (orthogonalResidual (W (τ t)) (frame0.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun j=>Z (τ t) (M j)) (α0 t)))=0)
    (g0 : Nat→R) (cal0 : Nat→Fin h→Fin a→R) (gp0 : ∀ t,0<g0 t)
    (van0 : ∀ j,RealConverges (fun t=>g0 t*orthogonalResidual (W (τ t)) (frame0.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun u=>Z (τ t) (M u)) (α0 t)) j) 0)
    (room0 : ∀ i,RealConverges (fun t=>s (τ t)/(g0 t*α0 t i)) 0)
    (cRoom0 : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (cal0 t i j/(g0 t*α0 t j))≤C)
    (cL0 : ∀ i j,RealConverges (fun t=>coordinates
      (fun l=>orthogonalResidual (W (τ t)) (frame0.2.2.2.2.2.2.2.1 (τ t)) (Z (τ t) (M l))) (cal0 t i) j) (E i j)) :
    OneMacroTerminalSevenResidual base Z F (1+f-budget) := by
  classical
  let good := fun D=>D∈base
  let V : Fin 1→Fin (n+7)→R := fun _=>v D
  let wD := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have vDL : RealConverges wD 0 := dz ▸ iw _ dm0
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G frame0
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let Wτ := fun t=>W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frame := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts frame0
  obtain ⟨_,owners,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frame.2.2.2.2.2.2.2.1 o M
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,PB,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ W0 (fun u a=>Lτ _ _ (WL u a)) Zτ o good sτ K H Q S G
      (fun t=>sp (τ t)) frame M Mm (fun _ _ h=>Mi h) owners loc oi po co oh α0 αp0 αm0 αrate0
      E v ω αprobe0 (fun D h=>Lτ _ _ (iw D h)) (fun D h a=>Lτ _ _ (iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Lσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs frame0
  let α := fun t=>α0 (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (M u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (PB.p u)) (PB.hp t) (U t)
  let Pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (owners u)) (oh (σ t)) (U t)
  have PrE : Pr=Pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  have wl : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xl u : RealConverges (fun t=>w t*Pr t u) (x u) := by dsimp only [w];rw [PrE];exact xL u
  let Head := joinVectors W0 E
  have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 EI ew
  have WD a : dot (W0 a) (v D)=0 := geo.2.1 _ (dm0) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ (dm0)) a
  have yn a b : dot (Head a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y b)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using geo.2.2 _ (fm b) _ (yl b) a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using ey a b) a
  have xn a : dot (Head a) x=0 := Fin.addCases (motive:=fun a=>dot (Head a) x=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using xE a) a
  have vn a b : dot (Head a) (V b)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (V b)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left,V] using WD a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right,V] using E_D a) a
  have vY a b : dot (V a) (y b)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (F b)) wD _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) vDL (iv _ (dm0)) (yl b)
      (fun t=>frame0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (dm0) (fm b) (df b))
  rcases one_macro_after_blend_terminal_or_supportSevenResidual dim0 Wρ Head Hi Zρ o good sρ K S M F fm Fd
      α PB V VI (fun i j h=>False.elim (h (Subsingleton.elim i j))) x Ω y xM xn yn vn
      (fun _=>pol _ (dm0) dm (dz)) vY (fun i j=>Lρ _ _ (yl i j)) wl xl with a|b|⟨z,c,c0,rep,⟨k,kp⟩,_,oy⟩
  · exact Or.inl ⟨⟨ρ,rs,_,M,apos,Mm,Fd,α,(fun t u=>le_of_lt (αp0 (σ t) u)),(fun t=>αm0 (σ t)),a⟩⟩
  · exact Or.inr ⟨ρ,rs,b⟩
  · let T := joinVectors E V
    have TI : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _ EI VI (fun a _=>E_D a)
    have TW a b : dot (W0 a) (T b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (T b)=0)
      (fun b=>by simpa only [T,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [T,joinVectors,Fin.addCases_right,V] using WD a) b
    have TY a b : dot (T a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (T a) (y b)=0)
      (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using ey a b)
      (fun a=>by rw [Subsingleton.elim a k];simpa only [T,joinVectors,Fin.addCases_right] using oy k kp b) a
    let Res := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
    have XG u : RealConverges (fun t=>w t*Res t u) (x u) := by dsimp only [w];rw [PrE];exact xG u
    have xnz : ∃ a,x a≠0 := by
      apply Classical.byContradiction
      intro no
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
      rw [E,z] at xM
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
      grind only
    obtain ⟨coord,nl⟩ := xnz
    let g := fun t=>g0 (σ t)
    have gap := vanishing_to_nonzero_scale_ratio (fun t=>Res t coord) g w (x coord) nl
      (fun _=>compact_weight_positive _ _) (Lσ _ _ (van0 coord)) (XG coord)
    let α' := fun t=>cal0 (σ t)
    have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (α' t ei a/(g t*α t a))≤C := by
      obtain ⟨C,C0,N,CL⟩ := cRoom0 ei a
      exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    let D1 : Fin 1→CentroidBlock m := fun _=>D
    let All := Fin.addCases (motive:=fun _=>CentroidBlock m) M D1
    have allm k : All k∈base := Fin.addCases (motive:=fun l=>All l∈base)
      (fun l=>by simpa only [All,Fin.addCases_left] using Mm l)
      (fun _=>by simpa only [All,Fin.addCases_right,D1] using dm0) k
    have alli : Function.Injective All := fin_join_injective_disjoint M D1 Mi
      (fun _ _ _=>Subsingleton.elim _ _) (fun i _=>Ne.symm (dm i))
    have allf i k : F i≠All k := Fin.addCases (motive:=fun l=>F i≠All l)
      (fun l=>by simpa only [All,Fin.addCases_left] using Fd i l)
      (fun _=>by simpa only [All,Fin.addCases_right,D1] using Ne.symm (df i)) k
    have deficit := nested_fine_macro_deficit_limit U (fun t=>Zρ t D) Pr (fun t=>Zρ t D)
      w (fun t=>wD (ρ t)) K x (v D)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (z ▸ wl) (Lρ _ _ vDL) xl (fun a=>Lρ _ _ (iv _ (dm0) a)) (PB.external_relative D (dm0) dm)
    obtain ⟨J,θ,θp,θm,θrate,θprobe⟩ := multistage_regular_exact_retune_from_actual_rates Wρ W0 geo.1
      (fun i j=>Lρ _ _ (WL i j)) E V TI TW Zρ o good M D1 allm alli sρ w g K H Q S G
      fr (fun t=>sp (ρ t)) (fun t=>gp0 (σ t)) (fun _=>compact_weight_positive _ _) gap α α'
      (fun t=>αp0 (σ t)) (fun t=>αm0 (σ t)) cRoom x c (fun _=> -(dot x (v D)))
      (fun a=>by rw [Subsingleton.elim a k];exact kp) rep
      (fun i j=>Lσ _ _ (cL0 i j)) (fun _ j=>Lρ _ _ (iv _ (dm0) j)) (fun _=>Lρ _ _ vDL) XG
      (fun _=>deficit) (fun i=>Lσ _ _ (room0 i)) (fun i j=>Lσ _ _ (αrate0 i j))
    let η := fun t=>t+J
    have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
    let ψ := fun t=>ρ (η t)
    have ps := strict_steps_compose_sequences ρ η rs es
    let LL := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H ψ ps
    let fp := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps frame0
    have dim : (h+1)+budget=7 := by omega
    have result := prepared_single_merge_no_guards_terminalSevenResidual fp ω v F y All (by omega) allm alli fm allf
      (fun i j=>LL _ _ (yl i j)) T TI TW TY dim (fun i j=>LL _ _ (WL i j)) (fun t=>sp (ψ t))
      (fun D h=>LL _ _ (iw D h)) (fun D h j=>LL _ _ (iv D h j)) θ θp θm θrate θprobe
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
