import AWGNFourteenthHeightEightSecondaryMixedOneSparePair
import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthRepeatedOneGuardScheduled

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_second_single_spare_support_with_sponsor {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3) (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (2+(2+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i)
    (k k' : Fin 2) (kk : k≠k') :
    let p := (P.cov j).pk
    let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ i,I i=Fin.natAdd 2 (Fin.castAdd f k)) → (∀ i,I i≠Fin.natAdd 2 (Fin.castAdd f k')) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ((∃ J : Nat,∃ H2 : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.cases (d 0) (fun _ : Fin 1=>l k)) P y,
      ∀ t,H2.stage.σ t=H.stage.σ (σ (t+J))) ∧
      O.weight=0 ∧ (∃ r:R,0<r ∧ (∀ u,O.val u+r*v (B.D (l k)) u=0)) ∧
      dot (v (B.D (l k))) (v (B.D (l k')))=0) ∨
    (p.weight=0 ∧ ∃ c : R,0<c ∧ (∀ u,p.val u+c*v (B.D (l k)) u=0) ∧
      (∀ u,dot (v (B.D (l k))) (y u)=0) ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0) ∨
    (B.k j=2 ∧ O.weight=0 ∧ p.weight=0 ∧
      ∃ (u w : R),0<u ∧ 0<w ∧ (∀ a,O.val a+u*p.val a+w*v (B.D (l k)) a=0) ∧
      CoordinateIndependent (Fin.cases p.val (fun _ : Fin 1=>v (B.D (l k)))) ∧
      dot p.val (v (B.D (l k')))=0 ∧ (∀ f,dot p.val (y f)=0) ∧
      (∀ f,dot (v (B.D (l k))) (y f)=0) ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0) := by
  intro p V g Iz cz bas ort hit no
  let X : Fin 2→Fin (n+7)→R := Fin.cases O.val (fun _ : Fin 1=>p.val)
  let G := fun k=>v (B.D (l k))
  let w := extendRegularWeight I c
  let XX (j : Fin 2) := Fin.castAdd (2+f) j
  let GG (k : Fin 2) := Fin.natAdd 2 (Fin.castAdd f k)
  let FF (k : Fin f) := Fin.natAdd 2 (Fin.natAdd 2 k)
  have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  obtain ⟨w0,wf,wg,whead,_,wm,wo,wb⟩ := two_head_guard_circuit_weight_split X G y
    (Fin.cases O.weight (fun _ : Fin 1=>p.weight)) GI I Ii c cp Iz cz bas ort
    (let ⟨i,e⟩ := hit; ⟨i,k,e⟩)
  have wa : (∀ j,0<w j ↔ ∃ i,I i=j) := (positive_circuit_weight_view V I Ii c cp cz bas ort).2.2.1
  have pp : 0<w (GG k) := (wa _).2 hit
  have zz : w (GG k')=0 := extend_regular_weight_at_inactive I c _ no
  have gD k : V (GG k)=G k := by simp only [V,GG,G,Fin.addCases_left,Fin.addCases_right]
  have gF k : V (FF k)=y k := by simp only [V,FF,Fin.addCases_right]
  have gX0 : V (XX 0)=O.val := rfl
  have gX1 : V (XX 1)=p.val := rfl
  have oy f : dot (G k) (y f)=0 := by
    have h : dot (V (GG k)) (V (FF f))=0 := wo (GG k) (FF f) pp (wf f)
    rwa [gD,gF] at h
  have oj (z : w (XX 1)=0) : dot (G k) p.val=0 := by
    have h : dot (V (GG k)) (V (XX 1))=0 := wo (GG k) (XX 1) pp z
    rwa [gD,gX1] at h
  have guardOr : dot (G k) (G k')=0 := by
    have h : dot (V (GG k)) (V (GG k'))=0 := wo (GG k) (GG k') pp zz
    rwa [gD,gD] at h
  have dim j : coordinates G (fun k=>w (GG k)) j=w (GG k)*G k j := by
    rw [awgn_coordinates_two]
    have both : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases both k with rfl|rfl <;> rcases both k' with rfl|rfl
    · exact False.elim (kk rfl)
    · rw [zz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
    · rw [zz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    · exact False.elim (kk rfl)
  let α := w (XX 0)
  let β := w (XX 1)
  let χ := w (GG k)
  have rel u : α*O.val u+β*p.val u+χ*G k u=0 := by
    have m := wm u
    rw [dim] at m
    exact m
  by_cases both : 0<α ∧ 0<β
  · let T : Fin 2→Fin (2+(2+f)) := Fin.cases (XX 1) (fun _=>GG k)
    have Ti : Function.Injective T := by
      intro a b e
      have aa : ∀ x : Fin 2,x=0 ∨ x=1 := by decide
      rcases aa a with rfl|rfl <;> rcases aa b with rfl|rfl
      · rfl
      · have z := congrArg (fun x : Fin (2+(2+f))=>x.val) e
        change 1=2+k.val at z
        omega
      · have z := congrArg (fun x : Fin (2+(2+f))=>x.val) e
        change 2+k.val=1 at z
        omega
      · rfl
    have Tp j : 0<w (T j) := Fin.cases (motive:=fun j=>0<w (T j)) both.2 (fun _=>pp) j
    have Tn j : T j≠XX 0 := by
      refine Fin.cases (motive:=fun j=>T j≠XX 0) ?_ ?_ j
      · intro e
        have h := congrArg (fun x : Fin (2+(2+f))=>x.val) e
        change 1=0 at h
        omega
      · intro _ e
        have h := congrArg (fun x : Fin (2+(2+f))=>x.val) e
        change 2+k.val=0 at h
        omega
    have Te : (fun j=>V (T j))=Fin.cases p.val (fun _ : Fin 1=>G k) := by
      funext j
      exact Fin.cases (motive:=fun j=>V (T j)=Fin.cases p.val (fun _ : Fin 1=>G k) j) gX1 (fun _=>gD k) j
    have TInd : CoordinateIndependent (Fin.cases p.val (fun _ : Fin 1=>G k)) := Te ▸ wb T Ti Tp _ both.1 Tn
    have qk : dot p.val (G k')=0 := by
      have h : dot (V (XX 1)) (V (GG k'))=0 := wo (XX 1) (GG k') both.2 zz
      rwa [gX1,gD] at h
    have qy f : dot p.val (y f)=0 := by
      have h : dot (V (XX 1)) (V (FF f))=0 := wo (XX 1) (FF f) both.2 (wf f)
      rwa [gX1,gF] at h
    have rel' u : O.val u+(β/α)*p.val u+coordinates (fun _ : Fin 1=>G k) (fun _=>χ/α) u=0 := by
      have h := awgn_normalize_quad α β χ 0 (O.val u) (p.val u) (G k u) 0 both.1 (by
        simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel u)
      simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
    by_cases pair : B.k j=1
    · exact Or.inl (H.height_eight_secondary_mixed_guards_with_spare_pair_terminal (by omega) pair (fun _ : Fin 1=>l k)
        (fun _ _ _=>Subsingleton.elim _ _) (fun u _=>dl u k) (fun u _=>cross u k) σ ss O (wg 0 both.1)
        (wg 1 both.2) _ (dual_positive_quantities_nonzero _ _ both.2 both.1).2.2.2
        (fun _=>χ/α) (fun _=>(dual_positive_quantities_nonzero _ _ pp both.1).2.2.2) rel' TInd (l k')
        (fun u=>dl u k') (fun _ e=>kk (li e)) (fun u=>cross u k') (fun _=>guardOr) qk qy (fun _=>oy) K0 sp yl)
    · have tri : B.k j=2 := by have ip:=B.kpos i;have jp:=B.kpos j;omega
      have norm a : O.val a+(β/α)*p.val a+(χ/α)*G k a=0 := by
        simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using rel' a
      exact Or.inr (Or.inr (Or.inr ⟨tri,wg 0 both.1,wg 1 both.2,β/α,χ/α,
        (dual_positive_quantities_nonzero _ _ both.2 both.1).2.2.2,
        (dual_positive_quantities_nonzero _ _ pp both.1).2.2.2,norm,TInd,qk,qy,oy,guardOr⟩))
  · have one : (0<α ∧ β=0) ∨ (α=0 ∧ 0<β) := by
      have a0 := w0 (XX 0)
      have b0 := w0 (XX 1)
      change 0≤α at a0
      change 0≤β at b0
      change 0<α ∨ 0<β at whead
      grind only
    rcases one with ⟨ap,bz⟩|⟨az,bp⟩
    · have h u : O.val u+(χ/α)*G k u=0 := by
        have h := awgn_normalize_quad α χ 0 0 (O.val u) (G k u) 0 0 ap (by
          have h := rel u;rw [bz] at h;grind only)
        simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
      have rp := (dual_positive_quantities_nonzero _ _ pp ap).2.2.2
      exact Or.inr (Or.inl ⟨H.head_absorbs_one_as_two_scheduled (l k) (dl 0 k) (cross 0 k) σ ss O (wg 0 ap) (χ/α)
        rp h oy (oj bz) K0 sp,wg 0 ap,⟨χ/α,rp,h⟩,guardOr⟩)
    · have h u : p.val u+(χ/β)*G k u=0 := by
        have h := awgn_normalize_quad β χ 0 0 (p.val u) (G k u) 0 0 bp (by
          have h := rel u;rw [az] at h;grind only)
        simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
      exact Or.inr (Or.inr (Or.inl ⟨wg 1 bp,χ/β,(dual_positive_quantities_nonzero _ _ pp bp).2.2.2,h,oy,guardOr⟩))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
