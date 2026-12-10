import AWGNNormalPlaneGraph

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

def detWeightA (a b c : Point) : R := perp a b*perp b c
def detWeightB (a b c : Point) : R := perp a b*perp c a
def detWeightC (a b : Point) : R := perp a b*perp a b

theorem det_weights_cancel (a b c : Point) :
    detWeightA a b c*a.x+detWeightB a b c*b.x+detWeightC a b*c.x=0 ∧
    detWeightA a b c*a.y+detWeightB a b c*b.y+detWeightC a b*c.y=0 := by
  unfold detWeightA detWeightB detWeightC perp
  constructor <;> grind

theorem det_weights_strict_if_positive_span (a b c : Point) (p q r : R)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hd : perp a b≠0)
    (hx : p*a.x+q*b.x+r*c.x=0)
    (hy : p*a.y+q*b.y+r*c.y=0) :
    0<detWeightA a b c ∧ 0<detWeightB a b c ∧ 0<detWeightC a b := by
  have H := nonzero_square_positive _ hd
  have E1 : r*detWeightA a b c=p*detWeightC a b := by
    unfold detWeightA detWeightC perp
    have A := congrArg (fun u : R=>u*b.y) hx
    have B := congrArg (fun u : R=>u*b.x) hy
    have Z : r*(b.x*c.y-b.y*c.x)=p*(a.x*b.y-a.y*b.x) := by grind
    grind
  have E2 : r*detWeightB a b c=q*detWeightC a b := by
    unfold detWeightB detWeightC perp
    have A := congrArg (fun u : R=>u*a.y) hx
    have B := congrArg (fun u : R=>u*a.x) hy
    have Z : r*(c.x*a.y-c.y*a.x)=q*(a.x*b.y-a.y*b.x) := by grind
    grind
  have C0 : 0<detWeightC a b := H
  refine ⟨?_,?_,C0⟩
  · have A := AwgnFieldToolkit.mul_pos hp C0
    by_cases J : 0<detWeightA a b c
    · exact J
    · have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hr)
        (show 0<=(0:R)-detWeightA a b c by grind)
      grind
  · have A := AwgnFieldToolkit.mul_pos hq C0
    by_cases J : 0<detWeightB a b c
    · exact J
    · have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hr)
        (show 0<=(0:R)-detWeightB a b c by grind)
      grind

end AwgnCompletion.PlanarAux

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_add_right finSum finSum_succ finSum_zero_size coordinates)

def coeffThree (a b c : R) (i : Fin 3) : R :=
  if i.val=0 then a else if i.val=1 then b else c

theorem sum_coeff_three (a b c : R) : finSum (coeffThree a b c)=a+b+c := by
  rw [finSum_succ,finSum_succ,finSum_succ,finSum_zero_size]
  simp [coeffThree] <;> grind

theorem coordinates_coeff_three {d : Nat} (x : Fin 3→Fin d→R) (a b c : R) (j : Fin d) :
    coordinates x (coeffThree a b c) j=a*x 0 j+b*x 1 j+c*x 2 j := by
  unfold coordinates
  rw [finSum_succ,finSum_succ,finSum_succ,finSum_zero_size]
  simp [coeffThree] <;> grind

/-- With positive rescaling factors, an exact positive dependence in the
two tail coordinates gives a mass-one convex combination of the original
normal vectors whose full sum is zero. -/
theorem normal_weighted_cancel_three {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) (X : Fin 3→Fin (m+2)→R)
    (hX : ∀ i j,dot (A i) (X j)=0)
    (w₀ w₁ w₂ p q r : R)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (he : ∀ j : Fin 2,p*(w₀*normalTail (X 0) j)+q*(w₁*normalTail (X 1) j)+
      r*(w₂*normalTail (X 2) j)=0) :
    let M := p*w₀+q*w₁+r*w₂
    let α := coeffThree ((p*w₀)/M) ((q*w₁)/M) ((r*w₂)/M)
    (∀ i,0<α i) ∧ finSum α=1 ∧ coordinates X α=(fun _=>0) := by
  intro M α
  have M0 : 0<M := by
    have A := AwgnFieldToolkit.mul_pos hp hw₀
    have B := AwgnFieldToolkit.mul_pos hq hw₁
    have C := AwgnFieldToolkit.mul_pos hr hw₂
    dsimp [M]
    grind
  have a0 : 0<(p*w₀)/M := by
    have A := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos hp hw₀) (inverse_positive_of_positive _ M0)
    grind
  have b0 : 0<(q*w₁)/M := by
    have A := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos hq hw₁) (inverse_positive_of_positive _ M0)
    grind
  have c0 : 0<(r*w₂)/M := by
    have A := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos hr hw₂) (inverse_positive_of_positive _ M0)
    grind
  have pdiv := AwgnFieldToolkit.div_mul_cancel (a:=p*w₀) (show M≠0 by grind)
  have qdiv := AwgnFieldToolkit.div_mul_cancel (a:=q*w₁) (show M≠0 by grind)
  have rdiv := AwgnFieldToolkit.div_mul_cancel (a:=r*w₂) (show M≠0 by grind)
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold α coeffThree
    split
    · exact a0
    · split
      · exact b0
      · exact c0
  · unfold α
    rw [sum_coeff_three]
    have Z : (((p*w₀)/M+(q*w₁)/M+(r*w₂)/M)-1)*M=0 := by dsimp only [M] at *; grind
    grind
  · have hz i : dot (A i) (coordinates X α)=0 := by
      rw [AwgnFieldProjection.dot_coordinates]
      simp only [hX,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    have hzero i : dot (A i) (fun _=>0)=0 := AwgnFieldProjection.dot_zero_right _
    apply normal_graph_same_tail A h _ _ hz hzero
    funext j
    change coordinates X α (Fin.natAdd m j)=0
    unfold α
    rw [coordinates_coeff_three]
    have H := he j
    change p*(w₀*X 0 (Fin.natAdd m j))+q*(w₁*X 1 (Fin.natAdd m j))+
      r*(w₂*X 2 (Fin.natAdd m j))=0 at H
    have Z : ((p*w₀)/M*X 0 (Fin.natAdd m j)+(q*w₁)/M*X 1 (Fin.natAdd m j)+
      (r*w₂)/M*X 2 (Fin.natAdd m j))*M=0 := by grind
    grind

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
