import AWGNSixteenthThreeHistoryLineBothAnchors
import AWGNSixteenthThreeHistoriesRetainedFamilyNormalFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnBisection (StrictSteps)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}

set_option maxHeartbeats 23000000 in
theorem D16ThreeHistoryResidualLinePacket.finish_merged_last_axis_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (sp : ∀ t,0<s t) (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (p : Fin (n+8)→R) (pp : 0<dot p p)
    (pn : ∀ a,dot (J.N a) p=0) (py : ∀ a,dot p (y a)=0)
    (pj : dot p (J.X j).val=0) (pk : dot p (J.X k).val=0)
    {a e : Nat} {M : Fin (a+1)→CentroidBlock m} {H : Fin e→Fin (n+8)→R}
    (mg : ∀ a,M a∈base) (mi : Function.Injective M)
    (fa : ∀ i a,B.F i≠M a)
    (mj : ∀ a b,J.A j a≠M b) (mk : ∀ a b,J.A k a≠M b)
    (keep : ∀ a,∃ b,H b=J.E i a) (ray : ∃ b,H b=p)
    (protect : ∀ c : Fin B.q,(∀ a b,B.A c a≠M b) ∨
      ((∀ a : Fin (B.k c),∃ b,H b=v (B.A c a.succ)) ∨
        (∀ a : Fin (B.k c),(∃ r b,J.E r b=v (B.A c a.succ)))))
    (L₀ : let ρ t := (J.L i).σ (J.σ t)
      let rs := strict_steps_compose_sequences (J.L i).σ J.σ (J.L i).ss J.ss
      let Q := P.rebase ρ rs
      ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) P.o (fun D=>D∈base) (fun t=>s (ρ t))
        K P.H P.Q P.S P.G Q.frame M H) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let ρ t := (J.L i).σ (J.σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences (J.L i).σ J.σ (J.L i).ss J.ss
  let Q := P.rebase ρ rs
  obtain ⟨δ,ds,⟨X⟩⟩ := L₀.compactOn_some Q.WL mg mi (fun t=>sp (ρ t)) ω v Q.iw Q.iv
  have xp : dot p X.val=0 := by obtain ⟨b,e⟩:=ray;exact e ▸ X.orthE b
  have xi b : dot (J.E i b) X.val=0 := by obtain ⟨a,e⟩:=keep b;exact e ▸ X.orthE a
  let X₀ := HistoricalCompactOn.unbaseSampledFrameEight (fr:=P.frame) ρ rs L₀ X
  let δ₀ t := ρ (L₀.σ (δ t))
  have es := strict_steps_compose_sequences ρ _ rs (strict_steps_compose_sequences L₀.σ δ L₀.ss ds)
  let tr : PhysicalCompactTrace P.frame M H P.W0 ω v δ₀ (fun t=>L₀.θ (δ t)) X.weight X.val :=
    ⟨X₀.block,X₀.limW,X₀.limV,X₀.global,X₀.mass,X₀.orthW,X₀.orthE,X₀.polar⟩
  have xa := J.cross j es (fun t a=>AwgnFieldToolkit.le_of_lt (L₀.tp (δ t) a)) (fun t=>L₀.tm (δ t)) tr mj
  have xb := J.cross k es (fun t a=>AwgnFieldToolkit.le_of_lt (L₀.tp (δ t) a)) (fun t=>L₀.tm (δ t)) tr mk
  have all r : ∀ b,dot (J.E r b) X.val=0 := by
    rcases (by decide : ∀ i j k : Fin 3,i≠j→i≠k→j≠k→∀ r,r=i∨r=j∨r=k) i j k ij ik jk r with rfl|rfl|rfl
    · exact xi
    · exact xa
    · exact xb
  have tx k (a : Fin (B.k k)) : dot (v (B.A k a.succ)) X.val=0 := by
    rcases protect k with dis|h|h
    · exact X.orthogonalPositiveCore _ (B.am k) (B.az k) dis (B.l k) (B.lp k) (B.lz k) a.succ
    · obtain ⟨i,e⟩ := h a
      exact e ▸ X.orthE i
    · obtain ⟨r,b,e⟩ := h a
      exact e ▸ all r b
  let N : Fin ((n+7)+1)→Fin (n+8)→R := Fin.cases p J.N
  have ni : CoordinateIndependent N := independent_orthogonal_cons _ _ pp J.NI
    (fun a=>(dot_comm _ _).trans (pn a))
  have l : n+8=(n+7)+1 := by omega
  let Nh (i : Fin (n+8)) := N (Fin.cast l i)
  have lift x (p₀ : dot p x=0) (q₀ : ∀ a,dot (J.N a) x=0) i : dot (Nh i) x=0 :=
    Fin.cases (motive:=fun i=>dot (N i) x=0) p₀ q₀ (Fin.cast l i)
  let Ls r := (J.L r).withExactScheduleSix (J.L i).σ (J.time i r)
  have eq (r : Fin 3) : Ls r=J.L r :=
    ActivatedSimplexGuards.withExactScheduleSix_eq_self (J.L r) (J.L i).σ (J.time i r)
  let S (r : Fin 3) : HistoricalCompactOn (Ls r) P.W0 ω v J.σ := (eq r).symm ▸ J.X r
  have sv (r : Fin 3) : (S r).val=(J.X r).val := by
    have aux (F : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame (J.A r) (J.E r))
        (e : F=J.L r) : ((e.symm ▸ J.X r) : HistoricalCompactOn F P.W0 ω v J.σ).val=(J.X r).val := by
      subst F
      rfl
    exact aux (Ls r) (eq r)
  let L₁ r := ((Ls r).exactSample J.σ J.ss).alongSixResidual L₀.σ L₀.ss
  have tm r t : (L₁ r).σ t=L₀.σ t := rfl
  let V r := ((S r).exactSample J.ss).along (fun t=>L₀.σ (δ t)) (strict_steps_compose_sequences L₀.σ δ L₀.ss ds)
  let W (r : Fin 3) : HistoricalCompactOn ((L₁ r).withExactScheduleSix L₀.σ (tm r)) P.W0 ω v δ :=
    ⟨(V r).weight,(V r).val,(V r).block,(V r).limW,(V r).limV,(V r).global,(V r).mass,
      (V r).orthW,(V r).orthE,(V r).polar⟩
  have wv (r : Fin 3) : (W r).val=(J.X r).val := sv r
  let U : Fin 0→Fin B.q := Fin.elim0
  obtain ⟨w⟩ := B.three_histories_retained_family_given_normal_full_span_eight Q
    (fun t=>sp (ρ t)) y (fun a b=>limit_along_strict_steps _ _ (yl a b) ρ rs)
    L₀ (L₁ j) (tm j) (L₁ k) (tm k) (J.ag k) (fun a b=>Ne.symm (mk b a))
    (J.sep j k jk) (fun a=>J.fa a k) mg (J.ag j)
    (fun a b=>Ne.symm (mj b a)) (fun a=>J.fa a j) fa δ ds X (W j) (W k)
    U (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a)
    Nh (independent_rows_cast l N ni) (lift _ xp (J.absorb _ X.orthW all tx))
    (by rw [wv];exact lift _ pj (J.nX j)) (by rw [wv];exact lift _ pk (J.nX k))
    (fun a=>Fin.elim0 a) (fun a=>lift _ (py a) (J.nY a))
  exact ⟨w.unbaseSampled ρ rs⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
