import AWGNDependentFamilySubtargetEnergy
import AWGNTwelfthTwoMacroTwoGuardTetradDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnBisection (StrictSteps)

structure DependentSizedSubtargetWitness {m d f : Nat} (n : Nat) (good : CentroidBlock m→Prop)
    (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m) (k : Nat) where
  σ : Nat→Nat
  ss : StrictSteps σ
  arity : Fin n→Nat
  A : (i : Fin n)→Fin (arity i+1)→CentroidBlock m
  ag : ∀ i j,good (A i j)
  aa : ∀ i j,i≠j→∀ u w,A i u≠A j w
  af : ∀ i j k,A i j≠F k
  α : Nat→(i : Fin n)→Fin (arity i+1)→R
  ap : ∀ t i j,0≤α t i j
  am : ∀ t i,finSum (α t i)=1
  edges : HasTargetDotEdges k (fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z (σ t) (A i j)) (α t i)) (fun i=>Z (σ t) (F i)))

set_option maxHeartbeats 13000000 in
theorem append_guard_family_sized_witness {m d f q b k : Nat} (ar : Fin q→Nat)
    (good : CentroidBlock m→Prop) (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m)
    (A : (i : Fin q)→Fin (ar i+1)→CentroidBlock m) (D : Fin b→CentroidBlock m)
    (am : ∀ i a,good (A i a)) (dm : ∀ j,good (D j)) (da : ∀ j i a,D j≠A i a) (di : Function.Injective D)
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b) (af : ∀ i a b,A i a≠F b) (df : ∀ j b,D j≠F b)
    (σ : Nat→Nat) (ss : StrictSteps σ) (al : Nat→(i : Fin q)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤al t i j) (alm : ∀ t i,finSum (al t i)=1)
    (E : HasTargetDotEdges k (fun t=>Fin.addCases
      (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i))
      (Fin.addCases (fun j=>Z (σ t) (D j)) (fun a=>Z (σ t) (F a))))) :
    Nonempty (DependentSizedSubtargetWitness (q+b) good Z F k) := by
  let ar' : Fin (q+b)→Nat := Fin.addCases ar (fun _ : Fin b=>0)
  have eqL i : ar' (Fin.castAdd b i)+1=ar i+1 := by simp only [ar',Fin.addCases_left]
  have eqR i : ar' (Fin.natAdd q i)+1=1 := by simp only [ar',Fin.addCases_right,Nat.zero_add]
  let A' : (i : Fin (q+b))→Fin (ar' i+1)→CentroidBlock m :=
    Fin.addCases (motive:=fun i=>Fin (ar' i+1)→CentroidBlock m)
      (fun i a=>A i (Fin.cast (eqL i) a)) (fun j _=>D j)
  let l' : Nat→(i : Fin (q+b))→Fin (ar' i+1)→R := fun t=>
    Fin.addCases (motive:=fun i=>Fin (ar' i+1)→R)
      (fun i a=>al t i (Fin.cast (eqL i) a)) (fun _ _=>1)
  have AL i a : A' (Fin.castAdd b i) a=A i (Fin.cast (eqL i) a) := by simp only [A',Fin.addCases_left]
  have AR i a : A' (Fin.natAdd q i) a=D i := by simp only [A',Fin.addCases_right]
  have lL t i a : l' t (Fin.castAdd b i) a=al t i (Fin.cast (eqL i) a) := by simp only [l',Fin.addCases_left]
  have lR t i a : l' t (Fin.natAdd q i) a=1 := by simp only [l',Fin.addCases_right]
  have ag i : ∀ a,good (A' i a) := Fin.addCases (motive:=fun i=>∀ a,good (A' i a))
    (fun i a=>by rw [AL];exact am i _) (fun i a=>by rw [AR];exact dm i) i
  have af' i : ∀ a j,A' i a≠F j := Fin.addCases (motive:=fun i=>∀ a j,A' i a≠F j)
    (fun i a j=>by rw [AL];exact af i _ j) (fun i a j=>by rw [AR];exact df i j) i
  have aap i j (ne : i≠j) : ∀ a b,A' i a≠A' j b := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→∀ a b,A' i a≠A' j b) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd b i≠j→∀ a b,A' (Fin.castAdd _ i) a≠A' j b) ?_ ?_ j
      · intro j ne a b;rw [AL,AL];exact aa _ _ (fun e=>ne (congrArg (Fin.castAdd _) e)) _ _
      · intro j _ a b;rw [AL,AR];exact Ne.symm (da j i _)
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd q i≠j→∀ a b,A' (Fin.natAdd q i) a≠A' j b) ?_ ?_ j
      · intro j _ a b;rw [AR,AL];exact da i j _
      · intro j ne a b;rw [AR,AR];exact fun e=>ne (congrArg (Fin.natAdd _) (di e))
  have lp t i : ∀ a,0≤l' t i a := Fin.addCases (motive:=fun i=>∀ a,0≤l' t i a)
    (fun i a=>by rw [lL];exact ap t i _) (fun i a=>by rw [lR];grind only) i
  have lm t i : finSum (l' t i)=1 := by
    refine Fin.addCases (motive:=fun i=>finSum (l' t i)=1) ?_ ?_ i
    · intro j
      have eq : l' t (Fin.castAdd b j)=(fun u=>al t j (Fin.cast (eqL j) u)) := funext (lL t j)
      rw [eq,cast_fin_sum]
      exact alm t j
    · intro j
      rw [←cast_fin_sum (eqR j).symm (l' t (Fin.natAdd q j)),AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,lR]
  have vel t : (fun i=>coordinates (fun u=>Z (σ t) (A' i u)) (l' t i))=
      Fin.addCases (motive:=fun _=>Fin d→R)
        (fun i=>coordinates (fun u=>Z (σ t) (A i u)) (al t i)) (fun i=>Z (σ t) (D i)) := by
    funext i j
    let X := fun l=>coordinates (fun u=>Z (σ t) (A l u)) (al t l)
    let Y := fun l=>Z (σ t) (D l)
    change coordinates (fun u=>Z (σ t) (A' i u)) (l' t i) j=Fin.addCases (motive:=fun _=>Fin d→R) X Y i j
    refine Fin.addCases (motive:=fun i=>coordinates (fun u=>Z (σ t) (A' i u)) (l' t i) j=
      Fin.addCases (motive:=fun _=>Fin d→R) X Y i j) ?_ ?_ i
    · intro i
      rw [Fin.addCases_left]
      change finSum (fun a=>l' t (Fin.castAdd b i) a*Z (σ t) (A' (Fin.castAdd b i) a) j)=_
      have eq : (fun a=>l' t (Fin.castAdd b i) a*Z (σ t) (A' (Fin.castAdd b i) a) j)=
          (fun a=>al t i (Fin.cast (eqL i) a)*Z (σ t) (A i (Fin.cast (eqL i) a)) j) := by
        funext a;rw [lL,AL]
      rw [eq]
      exact cast_fin_sum (eqL i) (fun a=>al t i a*Z (σ t) (A i a) j)
    · intro i
      rw [Fin.addCases_right]
      change finSum (fun a=>l' t (Fin.natAdd q i) a*Z (σ t) (A' (Fin.natAdd q i) a) j)=_
      rw [←cast_fin_sum (eqR i).symm,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,lR,AR,Lean.Grind.Semiring.one_mul]
  let X : Nat→Fin ((q+b)+f)→Fin d→R := fun t=>Fin.addCases
    (fun i=>coordinates (fun a=>Z (σ t) (A' i a)) (l' t i)) (fun j=>Z (σ t) (F j))
  have sz : q+(b+f)=(q+b)+f := by omega
  have W : (fun t i=>X t (Fin.cast sz i))=
      (fun t=>Fin.addCases (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i))
        (Fin.addCases (fun j=>Z (σ t) (D j)) (fun a=>Z (σ t) (F a)))) := by
    funext t i
    have cast : Fin.cast sz.symm (Fin.cast sz i)=i := Fin.ext rfl
    simpa only [X,vel,cast] using (nested_guard_roles_reindex
      (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i)) (fun j=>Z (σ t) (D j))
      (fun j=>Z (σ t) (F j)) sz.symm (Fin.cast sz i)).symm
  exact ⟨⟨σ,ss,ar',A',ag,aap,af',l',lp,lm,(target_edges_cardinality_cast sz X).mp (W.symm ▸ E)⟩⟩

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
