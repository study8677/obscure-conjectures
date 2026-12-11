import AWGNPureTripleCalibrationScale
import AWGNThreeBlockEntryRateAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum joinVectors)

noncomputable def pureTripleCalRows {a b c : Nat}
    (u w : Nat→R) (β : Nat→Fin (b+1)→R) (γ : Nat→Fin (c+1)→R)
    (IA : Nat→Fin (a+1)→R) (IB : Nat→Fin (b+1)→R) (IC : Nat→Fin (c+1)→R) (t : Nat) :
    Fin ((((a+b)+c)+1)+1)→Fin (((a+1)+(b+1))+(c+1))→R :=
  let spike := fun (n : Nat) (i : Fin n) (x : R) (j : Fin n)=>if j=i then x else 0
  Fin.cases (entryJoin3 (fun _=>0) (fun j=>u t*β t j) (fun _=>0))
    (Fin.cases (entryJoin3 (fun _=>0) (fun _=>0) (fun j=>w t*γ t j))
      (entryJoin3
        (fun i : Fin a=>entryJoin3 (spike _ i.succ (IA t i.succ)) (fun _=>0) (fun _=>0))
        (fun i : Fin b=>entryJoin3 (fun _=>0) (spike _ i.succ (IB t i.succ)) (fun _=>0))
        (fun i : Fin c=>entryJoin3 (fun _=>0) (fun _=>0) (spike _ i.succ (IC t i.succ)))))

set_option maxHeartbeats 14500000 in
theorem pure_triple_calibration_rows_limits {a b c d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R) (C : Nat→Fin (c+1)→Fin d→R)
    (u w : Nat→R) (β : Nat→Fin (b+1)→R) (γ : Nat→Fin (c+1)→R)
    (IA : Nat→Fin (a+1)→R) (IB : Nat→Fin (b+1)→R) (IC : Nat→Fin (c+1)→R)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R) (vC : Fin (c+1)→Fin d→R)
    (q e : Fin d→R)
    (bM : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (cM : ∀ j,RealConverges (fun t=>w t*coordinates (C t) (γ t) j) (e j))
    (aL : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (bL : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (cL : ∀ i j,RealConverges (fun t=>IC t i*C t i j) (vC i j)) :
    let E : Fin ((((a+b)+c)+1)+1)→Fin d→R := Fin.cases q (Fin.cases e
      (entryJoin3 (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ) (fun i : Fin c=>vC i.succ)))
    ∀ i j,RealConverges (fun t=>coordinates (entryJoin3 (A t) (B t) (C t)) (pureTripleCalRows u w β γ IA IB IC t i) j) (E i j) := by
  classical
  intro E i j
  let U := fun t o=>coordinates (entryJoin3 (A t) (B t) (C t)) (pureTripleCalRows u w β γ IA IB IC t o) j
  have sum t (α : Fin (a+1)→R) (β : Fin (b+1)→R) (γ : Fin (c+1)→R) :
      coordinates (entryJoin3 (A t) (B t) (C t)) (entryJoin3 α β γ) j=
      coordinates (A t) α j+coordinates (B t) β j+coordinates (C t) γ j := by
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [entryJoin3_left,entryJoin3_middle,entryJoin3_right]
  have zero {n : Nat} (A : Fin n→Fin d→R) : coordinates A (fun _=>0) j=0 := by
    simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
  have spike {n : Nat} (A : Fin n→Fin d→R) (i : Fin n) (w : R) :
      coordinates A (fun j=>if j=i then w else 0) j=w*A i j := by
    unfold coordinates
    have e : (fun j'=> (if j'=i then w else 0)*A j' j)=(fun j'=>if j'=i then w*A i j else 0) := by
      funext j'
      by_cases h : j'=i
      · subst j';simp only [ite_true]
      · simp only [h,ite_false,AwgnFieldToolkit.zero_mul]
    rw [e,AwgnFieldProjection.finSum_single]
  change RealConverges (fun t=>U t i) (E i j)
  refine Fin.cases (motive:=fun i=>RealConverges (fun t=>U t i) (E i j)) ?_ ?_ i
  · simpa only [U,pureTripleCalRows,Fin.cases_zero,sum,zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,
      AwgnFieldProjection.coordinates_scale,E] using bM j
  · intro i
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>U t i.succ) (E i.succ j)) ?_ ?_ i
    · simpa only [U,pureTripleCalRows,Fin.cases_succ,Fin.cases_zero,sum,zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,
        AwgnFieldProjection.coordinates_scale,E] using cM j
    · intro i
      refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>U t i.succ.succ) (E i.succ.succ j)) ?_ ?_ i
      · intro i
        refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>U t (Fin.castAdd c i).succ.succ) (E (Fin.castAdd c i).succ.succ j)) ?_ ?_ i
        · intro i
          simpa only [U,pureTripleCalRows,Fin.cases_succ,entryJoin3_left,sum,spike,zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,E] using aL i.succ j
        · intro i
          simpa only [U,pureTripleCalRows,Fin.cases_succ,entryJoin3_middle,sum,spike,zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,E] using bL i.succ j
      · intro i
        simpa only [U,pureTripleCalRows,Fin.cases_succ,entryJoin3_right,sum,spike,zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,E] using cL i.succ j

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
