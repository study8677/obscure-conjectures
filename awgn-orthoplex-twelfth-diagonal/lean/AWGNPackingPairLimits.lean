import AWGNFourthDiagonalStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem two_site_dependency_equal_half {d : Nat}
    (V : Fin 2→Fin d→R) (w : Fin 2→R) (hm : finSum w=1)
    (hw : ∀ i,2*w i≤1) (hd : ∀ j,coordinates V w j=0) :
    w 0=1/2 ∧ w 1=1/2 ∧ ∀ j,V 0 j= -V 1 j := by
  have I := hw 0
  have J := hw 1
  have E : w 0+w 1=1 := by
    have K := hm
    rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at K
    exact K
  have H : ((1:R)/2)*2=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have Z₀ : 2*w 0=1 := by grind
  have Z₁ : 2*w 1=1 := by grind
  have h₀ : w 0=1/2 := by
    have F := congrArg (fun u : R=>u*(1/2)) Z₀
    grind
  have h₁ : w 1=1/2 := by
    have F := congrArg (fun u : R=>u*(1/2)) Z₁
    grind
  refine ⟨h₀,h₁,fun j=>?_⟩
  have G := hd j
  unfold coordinates at G
  rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at G
  change w 0*V 0 j+w 1*V 1 j=0 at G
  rw [h₀,h₁] at G
  grind

theorem saturated_rank_antipodes {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (h : countSites L=2*C.singularCount)
    (hn : ∀ B∈L,0<B.count) :
    ∀ B∈L, ∃ k : B.count=2,∀ j,B.vector (Fin.cast k.symm 0) j= -B.vector (Fin.cast k.symm 1) j := by
  induction C with
  | nil => simp
  | @cons B L ix hx tail K C ih =>
    have D := K.rankLost_le_size
    have S := C.kept_summary.2.1
    have hB : 0<B.count := hn B List.mem_cons_self
    have hL : ∀ D∈L,0<D.count := fun D hd=>hn D (List.mem_cons_of_mem _ hd)
    have p : B.count=2*K.rankLost := by
      change B.count+countSites L=2*(K.rankLost+C.singularCount) at h
      omega
    have q : countSites L=2*C.singularCount := by
      change B.count+countSites L=2*(K.rankLost+C.singularCount) at h
      omega
    intro A hA
    rcases List.mem_cons.mp hA with e|e
    · subst A
      cases K with
      | regular B hi =>
        change B.count=0 at p
        omega
      | @singular n W w hw hm hd hu ht =>
        change n+1=2 at p
        have j : n=1 := by omega
        subst n
        exact ⟨rfl,(two_site_dependency_equal_half W w hm (fun i=>(hw i).2) hd).2.2⟩
    · exact ih q hL A e

end AwgnFieldProjection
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
