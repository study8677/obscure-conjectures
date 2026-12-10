import AWGNWeightedTwoOppositePairsNonzero
import AWGNOppositeResidualDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem list_ofFn_injective_nodup {n : Nat} {a : Type} (F : Fin n→a)
    (hi : ∀ i j,F i=F j→i=j) : (List.ofFn F).Nodup := by
  induction n with
  | zero => simp
  | succ n step =>
    rw [List.ofFn_succ,List.nodup_cons]
    refine ⟨?_,step (fun i=>F i.succ) (fun i j eq=>Fin.succ_inj.mp (hi _ _ eq))⟩
    intro H
    obtain ⟨i,L⟩ := List.mem_ofFn.mp H
    have E := hi _ _ L
    exact Fin.succ_ne_zero i E

set_option maxHeartbeats 800000 in
theorem four_sources_and_finite_have_coverage {m k : Nat}
    (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R)
    (A B : Fin 2→CentroidBlock m) (FF : List (CentroidBlock m))
    (Fn : FF.Nodup) (am : ∀ i,A i∈base) (bm : ∀ i,B i∈base) (FS : FF⊆base)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k) (srcInj : ∀ i j,fourSource A B i=fourSource A B j→i=j)
    (fullLen : base.length=4+k) :
    let F := fun i : Fin k=>FF.get (Fin.cast lens.symm i)
    ∀ d∈base,(∀ i,d≠A i)→(∀ i,d≠B i)→∃ i,d=F i := by
  intro F
  let HH := List.ofFn (fourSource A B)
  have hm : ∀ i,(fourSource A B i)∈base := by
    intro i
    refine Fin.addCases (m:=2) (n:=2) (fun i=>?_) (fun j=>?_) i
    · rw [fourSource_left];exact am _
    · rw [fourSource_right];exact bm _
  have hm0 : ∀ i,ω (fourSource A B i)=0 := by
    intro i
    refine Fin.addCases (m:=2) (n:=2) (fun i=>?_) (fun j=>?_) i
    · rw [fourSource_left];exact az _
    · rw [fourSource_right];exact bz _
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
  have covers d (dm : d∈base) (a : ∀ i,d≠A i) (b : ∀ i,d≠B i) : ∃ i,d=F i := by
    have L := equal_length_nodup_subset_cover _ _ hn sub llen dm
    rcases List.mem_append.mp L with ha|hb
    · obtain ⟨i,E⟩ := List.mem_ofFn.mp ha
      have bad (i : Fin 4) : fourSource A B i≠d := by
        refine Fin.addCases (m:=2) (n:=2) (fun j=>?_) (fun j=>?_) i
        · rw [fourSource_left];exact Ne.symm (a _)
        · rw [fourSource_right];exact Ne.symm (b _)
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
