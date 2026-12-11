import AWGNPairWeightedProjection
import AWGNMultiscaleMixedAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale finSum_partition)

def triA {a b f : Nat} (i : Fin a) : Fin ((a+b)+f) := Fin.castAdd f (Fin.castAdd b i)
def triB {a b f : Nat} (j : Fin b) : Fin ((a+b)+f) := Fin.castAdd f (Fin.natAdd a j)
def triF {a b f : Nat} (l : Fin f) : Fin ((a+b)+f) := Fin.natAdd (a+b) l

theorem triA_ne_triB {a b f : Nat} (i : Fin a) (j : Fin b) :
    triA (b:=b) (f:=f) i≠triB j := by
  intro h
  have H := congrArg (fun k : Fin ((a+b)+f)=>k.val) h
  change i.val=a+j.val at H
  omega

theorem finSum_three_blocks {a b f : Nat} (u : Fin ((a+b)+f)→R) :
    finSum u=(finSum (fun i=>u (triA i))+finSum (fun j=>u (triB j)))+
      finSum (fun l=>u (triF l)) := by
  rw [finSum_partition,finSum_partition]
  rfl

theorem physical_weighted_cross_axis_slack {r m d : Nat} (x y : Fin m→Fin d→R) (T K : R)
    (ht : 0<T) (s : R) (hs : s=1/T)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (I : Fin r→Fin m) (j : Fin m) (hij : ∀ i,I i≠j)
    (w : Fin r→R) (hw : ∀ i,0≤w i) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    realAbs (dot (coordinates (fun i=>X (I i)) w) (V j))≤
      s*finSum (fun i=>w i*(K-dot (X (I i)) (X j))) := by
  intro X V
  have st : s*T=1 := by rw [hs]; exact AwgnFieldToolkit.div_mul_cancel (by grind)
  rw [dot_comm,dot_coordinates]
  have p i : realAbs (w i*dot (V j) (X (I i)))≤s*(w i*(K-dot (X (I i)) (X j))) := by
    have W : realAbs (w i)≤w i := by unfold realAbs; simp [hw i]
    obtain ⟨A,B,C,D⟩ := cap (I i) j (hij i)
    obtain ⟨_,H,_,_⟩ := physical_pair_sharp_box x y T K A B C D
    change realAbs (T*dot (X (I i)) (V j))≤K-dot (X (I i)) (X j) at H
    have J := abs_bound_from_positive_scale _ _ _ ht H
    let E := K-dot (X (I i)) (X j)
    have eq : E/T=s*E := by
      have R := AwgnFieldToolkit.div_mul_cancel (a:=E) (show T≠0 by grind)
      have P : (E/T-s*E)*T=0 := by grind
      grind
    change realAbs (dot (X (I i)) (V j))≤E/T at J
    rw [eq] at J
    rw [dot_comm (V j)]
    have G := abs_product_of_caps (w i) (dot (X (I i)) (V j)) (w i) (s*E) W J
    change realAbs (w i*dot (X (I i)) (V j))≤s*(w i*E)
    have Q : w i*(s*E)=s*(w i*E) := by grind
    rwa [Q] at G
  have W := abs_sum_of_caps _ _ p
  rwa [finSum_scale] at W

theorem physical_axis_cross_defect_slack {m d : Nat} (x y : Fin m→Fin d→R) (T K : R)
    (ht : 0<T) (s : R) (hs : s=1/T)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (i j : Fin m) (ne : i≠j) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    realAbs (axisDefect V i j)≤s*s*(K-dot (X i) (X j)) := by
  intro X V
  obtain ⟨A,B,C,D⟩ := cap i j ne
  obtain ⟨_,_,_,Z⟩ := physical_pair_sharp_box x y T K A B C D
  change realAbs ((T*T)*dot (V i) (V j))≤K-dot (X i) (X j) at Z
  let F := K-dot (X i) (X j)
  have Z₁ := realAbs_bounds ((T*T)*dot (V i) (V j))
  have Ez : (T*T)*axisDefect V i j= -((T*T)*dot (V i) (V j)) := by
    unfold axisDefect
    simp [ne] <;> grind
  have P : realAbs ((T*T)*axisDefect V i j)≤F := by
    rw [Ez]
    exact multiscale_abs_of_box _ _ ⟨by dsimp [F]; grind,by dsimp [F]; grind⟩
  have TT := AwgnFieldToolkit.mul_pos ht ht
  have E := abs_bound_from_positive_scale _ _ F TT P
  have st : s*T=1 := by rw [hs]; exact AwgnFieldToolkit.div_mul_cancel (by grind)
  have Rr := AwgnFieldToolkit.div_mul_cancel (a:=F) (show T*T≠0 by grind)
  have Eq : F/(T*T)=s*s*F := by
    have Hr : (F/(T*T)-s*s*F)*(T*T)=0 := by grind
    grind
  rwa [Eq] at E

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
