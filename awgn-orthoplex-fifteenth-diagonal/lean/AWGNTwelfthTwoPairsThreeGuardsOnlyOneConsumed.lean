import AWGNTwelfthTwoPairsThreeGuardFirstClassification
import AWGNTwelfthTwoActivatedThenOneSpare
import AWGNTwelfthTwoMacroAllGuardsLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 27000000 in
theorem TenthLowFamilyLabelsSixResidual.two_pairs_three_guards_only_one_consumed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=3) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    (∃ g : Nat,0<g ∧ Nonempty (DependentSizedSubtargetWitness g (fun D=>D∈base) Z B.F (f+1))) ∨
    ∃ (i j : Fin B.q) (d : Fin 1→Fin B.b) (l : Fin 2→Fin B.b) (u : Fin 1→R),
      i≠j ∧ Function.Injective l ∧ (∀ k a,d k≠l a) ∧
      (∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0) ∧ (P.cov i).pk.weight=0 ∧ (∀ k,0<u k) ∧
      (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D (d k))) u p)) ∧
      Nonempty (LowSomeGuardsInitialActivationSixResidual B i j d P y) := by
  rcases B.two_pairs_three_guard_initial_routes hq hb hh P K0 sp y yl with one|two|many|⟨_,notAll,a,I,c,_,_,Ii,Iz,cp,cz,bas,ort,_⟩
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl ⟨_,by omega,many⟩))
  rcases B.two_pairs_three_guard_first_classification hq hb hh P K0 sp y yl I Ii c cp Iz cz bas ort with one|
    ⟨i,j,u,ij,iz,u0,up,anti,oj,oy,od⟩
  · exact Or.inl one
  obtain ⟨g,e,ge,gp,d,l,di,li,dp,lz,sep,eq⟩ := finite_guard_support_partition (fun k=>v (B.D k)) u u0 up
  have rank : B.k i+B.k j=2 := by
    have cnt := B.two_tail_count hq i j ij
    have ht := B.height_count
    omega
  have ant : (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D (d k))) (fun k=>u (d k)) p)) := by
    simpa only [eq] using anti
  have census : g=1 ∨ g=2 ∨ g=3 := by omega
  rcases census with rfl|rfl|rfl
  · have size : e=2 := by omega
    subst e
    obtain ⟨H⟩ := B.low_some_guards_initial_activation i j ij d di P iz _ dp ant
      (fun a=>oj (d a) (dp a)) K0 sp y yl (fun a=>oy (d a) (dp a))
    exact Or.inr (Or.inr (Or.inr ⟨i,j,d,l,_,ij,li,sep,(fun k a=>od (d k) (l a) (dp k) (lz a)),iz,dp,ant,⟨H⟩⟩))
  · have size : e=1 := by omega
    subst e
    obtain ⟨H⟩ := B.low_some_guards_initial_activation i j ij d di P iz _ dp ant
      (fun a=>oj (d a) (dp a)) K0 sp y yl (fun a=>oy (d a) (dp a))
    rcases H.two_guards_activated_then_one_spare (l 0) ij (fun k=>sep k 0)
      (fun k=>od (d k) (l 0) (dp k) (lz 0)) rank iz _ dp ant K0 sp yl with many|two|one
    · exact Or.inr (Or.inr (Or.inl ⟨_,by omega,many⟩))
    · exact Or.inr (Or.inl two)
    · exact Or.inl one
  · have dj : Function.Injective (fun k : Fin B.b=>d (Fin.cast hb k)) :=
      fun a b q=>Fin.ext (congrArg (fun z : Fin 3=>z.val) (di q))
    have surj := fin_self_injection_surjective _ dj
    have pos k : 0<u k := by
      obtain ⟨t,h⟩ := surj k
      rw [←h]
      exact dp _
    exfalso
    exact notAll ⟨i,j,u,ij,iz,pos,anti⟩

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
