import AWGNDualFiniteLabelsCoverage

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 800000 in
theorem simplex_singleton_and_finite_have_coverage {m k h : Nat}
    (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R)
    (A : Fin h→CentroidBlock m) (B : CentroidBlock m) (FF : List (CentroidBlock m))
    (Fn : FF.Nodup) (am : ∀ i,A i∈base) (bm : B∈base) (FS : FF⊆base)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k) (srcInj : ∀ i j,(Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) i=(Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) j→i=j)
    (fullLen : base.length=(h+1)+k) :
    let F := fun i : Fin k=>FF.get (Fin.cast lens.symm i)
    ∀ d∈base,(∀ i,d≠A i)→d≠B→∃ i,d=F i := by
  intro F
  let HH := List.ofFn ((Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)))
  have hm : ∀ i,((Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) i)∈base := by
    intro i
    refine Fin.addCases (m:=h) (n:=1) (fun i=>?_) (fun j=>?_) i
    · rw [Fin.addCases_left];exact am _
    · rw [Fin.addCases_right];exact bm
  have hm0 : ∀ i,ω ((Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) i)=0 := by
    intro i
    refine Fin.addCases (m:=h) (n:=1) (fun i=>?_) (fun j=>?_) i
    · rw [Fin.addCases_left];exact az _
    · rw [Fin.addCases_right];exact bz
  have hn : (HH++FF).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨list_ofFn_injective_nodup _ srcInj,Fn,?_⟩
    intro a ha b hb ab
    obtain ⟨i,E⟩ := List.mem_ofFn.mp ha
    have H := fp b hb
    rw [←ab,←E,hm0] at H
    grind only
  have sub : HH++FF⊆base := by
    intro d hd
    rcases List.mem_append.mp hd with hh|ff
    · obtain ⟨i,E⟩ := List.mem_ofFn.mp hh
      rw [←E];exact hm _
    · exact FS ff
  have llen : (HH++FF).length=(base).length := by
    rw [List.length_append,fullLen,lens];simp [HH]
  have covers d (dm : d∈base) (a : ∀ i,d≠A i) (b : d≠B) : ∃ i,d=F i := by
    have L := equal_length_nodup_subset_cover _ _ hn sub llen dm
    rcases List.mem_append.mp L with ha|hb
    · obtain ⟨i,E⟩ := List.mem_ofFn.mp ha
      have bad (i : Fin (h+1)) : (Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B)) i≠d := by
        refine Fin.addCases (m:=h) (n:=1) (fun j=>?_) (fun j=>?_) i
        · rw [Fin.addCases_left];exact Ne.symm (a _)
        · rw [Fin.addCases_right];exact Ne.symm b
      exact False.elim (bad i E)
    · obtain ⟨i,E⟩ := List.get_of_mem hb
      refine ⟨Fin.cast lens i,?_⟩
      change d=FF.get (Fin.cast lens.symm (Fin.cast lens i))
      simpa only [Fin.cast_cast,Fin.cast_refl,id] using E.symm
  exact covers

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
