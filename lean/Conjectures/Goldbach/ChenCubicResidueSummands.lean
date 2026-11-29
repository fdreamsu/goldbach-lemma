import Mathlib
import Conjectures.Goldbach.B13BoundedStepProductSaving
import Conjectures.Cuts.Task200cb2ac309d434301f1b1c2
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FrontierNoSiegelZero
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Goldbach.RoughFifthMass

namespace Conjectures.Goldbach.ChenCubicResidueSummands

open scoped Classical

noncomputable section

def Chen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def Compatible (n : ℕ) : Prop :=
  ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
    Nat.mod (a + b) 91 = Nat.mod n 91 ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod a 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod b 13)

def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13)

/-- One quality parameter excludes quadratic real zeros at every conductor below
the chosen level. The lower endpoint of the zero interval is included. -/
theorem no_quadratic_exceptional_zero :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ P : ℝ, 3 ≤ P →
      ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ^2 = 1 →
      ∀ β : ℝ, 1-κ/Real.log P ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let κ := min (c/4) (1/2)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκc : κ ≤ c/4 := min_le_left _ _
  refine ⟨κ,hκ,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro P hP q _ hq χ hχ β hβ hβ'
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hqlog : 0 < Real.log ((q:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])
  have hle : Real.log ((q:ℝ)+2) ≤ 2*Real.log P := by
    calc
      _ ≤ Real.log (P^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (P-2)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlt : κ/Real.log P < c/Real.log ((q:ℝ)+2) := by
    apply (div_lt_div_iff₀ hlog hqlog).mpr
    calc
      _ ≤ κ*(2*Real.log P) := mul_le_mul_of_nonneg_left hle hκ.le
      _ < _ := by nlinarith [mul_pos (by linarith : 0 < c-2*κ) hlog]
  exact h q χ β hχ (by linarith) hβ'

def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, f t.1 * g t.2

private theorem convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    convolution f g n = convolution g f n := by
  simpa only [convolution, Prod.swap, mul_comm] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun t => g t.1 * f t.2))

def Cube (d : ℕ) (r : ZMod d) : Prop := ∃ u : ℕ, ((u ^ 3 : ℕ) : ZMod d) = r

/-- Residues of one summand for which all four linear forms avoid the local prime. -/
def unitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  Finset.univ.filter fun x => x != 0 && x + 2 != 0 && r - x != 0 && r - x + 2 != 0

def cubicUnitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  (unitClasses d r).filter fun x => x ∈ Finset.univ.image (fun t : ZMod d => t ^ 3)

theorem mem_cubicUnitClasses {d : ℕ} [NeZero d] {r x : ZMod d} :
    x ∈ cubicUnitClasses d r ↔ x ∈ unitClasses d r ∧ Cube d x := by
  rw [cubicUnitClasses, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
    exact ⟨t.val, by simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_image.mpr ⟨(t : ZMod d), Finset.mem_univ _, by simpa using ht⟩

/-- The two coordinates of a left summand are its class modulo seven and its
partner's class modulo thirteen. Together they determine its class modulo ninety-one. -/
def localCoordinates (n : ℕ) : ZMod 91 ≃ ZMod 7 × ZMod 13 :=
  (ZMod.chineseRemainder (show Nat.Coprime 7 13 by decide)).toEquiv.trans
    ((Equiv.refl (ZMod 7)).prodCongr (Equiv.subLeft (n : ZMod 13)))

def pairedResidues (n : ℕ) (A : Finset (ZMod 7)) (B : Finset (ZMod 13)) : Finset (ZMod 91) :=
  (A ×ˢ B).map (localCoordinates n).symm.toEmbedding

theorem mem_pairedResidues {n : ℕ} {A : Finset (ZMod 7)} {B : Finset (ZMod 13)} {x : ZMod 91} :
    x ∈ pairedResidues n A B ↔ (localCoordinates n x).1 ∈ A ∧ (localCoordinates n x).2 ∈ B := by
  simp only [pairedResidues, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]

def unitResidues (n : ℕ) := pairedResidues n (unitClasses 7 n) (unitClasses 13 n)
def cubicResidues (n : ℕ) := pairedResidues n (cubicUnitClasses 7 n) (cubicUnitClasses 13 n)

private theorem localCoordinates_sum (p q : ℕ) :
    localCoordinates (p + q) (p : ZMod 91) = ((p : ZMod 7), (q : ZMod 13)) := by
  simp [localCoordinates, Prod.map, Equiv.subLeft_apply]

private theorem mem_unitClasses_sum (d : ℕ) [Fact d.Prime] (p q : ℕ) :
    (p : ZMod d) ∈ unitClasses d (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime d := by
  rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero]
  simp [unitClasses, and_assoc]

theorem mem_unitResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ unitResidues (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime 91 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [unitResidues, mem_pairedResidues, localCoordinates_sum]
  simp only [Nat.cast_add]
  change (p : ZMod 7) ∈ unitClasses 7 (p + q) ∧ (q : ZMod 13) ∈ unitClasses 13 (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime (7 * 13)
  rw [mem_unitClasses_sum, add_comm (p : ZMod 13) q, mem_unitClasses_sum,
    Nat.coprime_mul_iff_right]
  rw [show q * (q + 2) * p * (p + 2) = p * (p + 2) * q * (q + 2) by ring]

theorem mem_cubicResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ cubicResidues (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime 91 ∧
      (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
      (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13) := by
  rw [← mem_unitResidues_sum, cubicResidues, unitResidues, mem_pairedResidues,
    mem_pairedResidues, localCoordinates_sum, mem_cubicUnitClasses, mem_cubicUnitClasses]
  simp only [Cube, ZMod.natCast_eq_natCast_iff']
  tauto

private theorem density_seven : ∀ r : ZMod 7, r ≠ 6 →
    1 ≤ (cubicUnitClasses 7 r).card ∧ (unitClasses 7 r).card ≤ 3 * (cubicUnitClasses 7 r).card := by
  decide

private theorem density_thirteen : ∀ r : ZMod 13,
    2 ≤ (cubicUnitClasses 13 r).card ∧
    2 * (unitClasses 13 r).card ≤ 9 * (cubicUnitClasses 13 r).card := by
  decide

theorem local_density (n : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    2 ≤ (cubicResidues n).card ∧ 2 * (unitResidues n).card ≤ 27 * (cubicResidues n).card := by
  have hclass := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  have h7 : (n : ZMod 7) ≠ 6 := by
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  obtain ⟨h7pos, h7ratio⟩ := density_seven n h7
  obtain ⟨h13pos, h13ratio⟩ := density_thirteen n
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product]
  refine ⟨Nat.mul_le_mul h7pos h13pos, ?_⟩
  calc
    _ = (unitClasses 7 n).card * (2 * (unitClasses 13 n).card) := by ring
    _ ≤ (3 * (cubicUnitClasses 7 n).card) * (9 * (cubicUnitClasses 13 n).card) :=
      Nat.mul_le_mul h7ratio h13ratio
    _ = _ := by ring

theorem local_density_sharp {n : ℕ} (hn : Nat.mod n 91 = 64) :
    (cubicResidues n).card = 2 ∧ (unitResidues n).card = 27 := by
  have h91 : Nat.ModEq 91 n 64 := hn
  have h7 : (n : ZMod 7) = 1 :=
    ((ZMod.natCast_eq_natCast_iff n 64 7).mpr (h91.of_dvd (by decide))).trans (by decide)
  have h13 : (n : ZMod 13) = 12 :=
    ((ZMod.natCast_eq_natCast_iff n 64 13).mpr (h91.of_dvd (by decide))).trans (by decide)
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product, h7, h13]
  decide

/-- One complete period after imposing any further conditions of period coprime to 91. -/
def sieveResidues {d : ℕ} (hd : Nat.Coprime 91 d) (A : Finset (ZMod 91))
    (S : Finset (ZMod d)) : Finset (ZMod (91 * d)) :=
  (A ×ˢ S).map (ZMod.chineseRemainder hd).symm.toEquiv.toEmbedding

theorem local_density_after_sieving {n d : ℕ} (hd : Nat.Coprime 91 d)
    (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (S : Finset (ZMod d)) :
    2 * S.card ≤ (sieveResidues hd (cubicResidues n) S).card ∧
    2 * (sieveResidues hd (unitResidues n) S).card ≤
      27 * (sieveResidues hd (cubicResidues n) S).card := by
  obtain ⟨hpos, hratio⟩ := local_density n h6 hc
  simp only [sieveResidues, Finset.card_map, Finset.card_product, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ hpos, Nat.mul_le_mul_right _ hratio⟩


private theorem cube_iff (d n : ℕ) :
    Cube d n ↔ ∃ u : ℕ, Nat.mod (u ^ 3) d = Nat.mod n d :=
  exists_congr fun u => ZMod.natCast_eq_natCast_iff' (u ^ 3) n d

def restrictCubes (d : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d k then f k else 0

private def reflected (d : ℕ) (r : ZMod d) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d (r - k) then h k else 0

private theorem convolution_reflect (d n : ℕ) (f h : ℕ → ℝ) :
    convolution (restrictCubes d f) h n = convolution f (reflected d n h) n := by
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  have hadd : (p : ZMod d) + q = n := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod d))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq : p + q = n)
  have heq : (n : ZMod d) - q = p := sub_eq_iff_eq_add.mpr hadd.symm
  by_cases hc : Cube d p <;> simp [restrictCubes, reflected, heq, hc]

def Majorized (h G : ℕ → ℝ) : Prop := ∀ k, 0 ≤ h k ∧ h k ≤ G k

private theorem restrict_majorized {h G : ℕ → ℝ} (hh : Majorized h G) (d : ℕ) :
    Majorized (restrictCubes d h) G := by
  intro k
  by_cases hc : Cube d k
  · simpa [restrictCubes, hc] using hh k
  · simpa [restrictCubes, hc] using (hh k).1.trans (hh k).2

/-- One-sided convolution comparison against all functions bounded by the sieve majorant. -/
def SieveComparison (D : Finset ℕ) (B : ℕ) (w m G err : ℕ → ℝ) : Prop :=
  ∀ h : ℕ → ℝ, Majorized h G → ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ n ∈ D, n ∉ E → convolution m h n ≤ convolution w h n + err n

/-- On each target residue class the restriction on the first summand is a fixed test
on the second. Taking the union of the exceptional sets costs one factor of the modulus. -/
theorem restrict_comparison {D : Finset ℕ} {B : ℕ} {w m G err : ℕ → ℝ}
    (hc : SieveComparison D B w m G err) (d : ℕ) [NeZero d] :
    SieveComparison D (d * B) (restrictCubes d w) (restrictCubes d m) G err := by
  intro h hh
  have htest (r : ZMod d) : Majorized (reflected d r h) G := by
    intro k
    by_cases hcube : Cube d (r - k)
    · simpa [reflected, hcube] using hh k
    · simpa [reflected, hcube] using (hh k).1.trans (hh k).2
  choose E hsize hbound using fun r : ZMod d => hc (reflected d r h) (htest r)
  refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
  · simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_biUnion_le_card_mul Finset.univ E B (fun r _ => hsize r)
  · intro n hn hout
    have he : n ∉ E (n : ZMod d) := fun hmem =>
      hout (Finset.mem_biUnion.mpr ⟨(n : ZMod d), Finset.mem_univ _, hmem⟩)
    simpa only [convolution_reflect] using hbound (n : ZMod d) n hn he

private theorem represented_of_positive {w : ℕ → ℝ} {n : ℕ}
    (hs : ∀ p, w p ≠ 0 → Chen p)
    (hp : 0 < convolution (restrictCubes 7 w) (restrictCubes 13 w) n) : Represented n := by
  by_contra hn
  have hz : convolution (restrictCubes 7 w) (restrictCubes 13 w) n = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨p, q⟩ hpq
    by_cases hl : Cube 7 p
    · by_cases hr : Cube 13 q
      · by_cases hwp : w p = 0
        · simp [restrictCubes, hwp]
        by_cases hwq : w q = 0
        · simp [restrictCubes, hwq]
        exact (hn ⟨p, q, hs p hwp, hs q hwq, Finset.HasAntidiagonal.mem_antidiagonal.mp hpq,
          (cube_iff 7 p).mp hl, (cube_iff 13 q).mp hr⟩).elim
      · simp [restrictCubes, hr]
    · simp [restrictCubes, hl]
  exact (ne_of_gt hp) hz

/-- Analytic inputs on one block. The model may itself fail on an exceptional set. -/
def BlockEstimate (D : Finset ℕ) (B : ℕ) : Prop :=
  ∃ (w m G err : ℕ → ℝ) (E : Finset ℕ),
    (∀ p, w p ≠ 0 → Chen p) ∧ Majorized w G ∧ Majorized m G ∧
    SieveComparison (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n)) B w m G err ∧ E.card ≤ B ∧
    ∀ n ∈ D, Nat.mod n 6 = 4 → Compatible n → n ∉ E →
      2 * err n < convolution (restrictCubes 7 m) (restrictCubes 13 m) n

theorem exception_card_le {D : Finset ℕ} {B : ℕ} (hb : BlockEstimate D B) :
    (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card ≤ 21 * B := by
  obtain ⟨w, m, G, err, E, hs, hw, hm, hc, hE, hlower⟩ := hb
  obtain ⟨L, hL, hleft⟩ := restrict_comparison hc 7 (restrictCubes 13 w) (restrict_majorized hw 13)
  obtain ⟨R, hR, hright⟩ := restrict_comparison hc 13 (restrictCubes 7 m) (restrict_majorized hm 7)
  have cover : D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n) ⊆ L ∪ R ∪ E := by
    intro n hn
    obtain ⟨hnD, h6, hloc, hbad⟩ := Finset.mem_filter.mp hn
    by_contra hout
    simp only [Finset.mem_union, not_or] at hout
    have hadm : n ∈ D.filter (fun k => Nat.mod k 6 = 4 ∧ Compatible k) :=
      Finset.mem_filter.mpr ⟨hnD, h6, hloc⟩
    have h₁ := hleft n hadm hout.1.1
    have h₂ := hright n hadm hout.1.2
    rw [convolution_comm (restrictCubes 13 m), convolution_comm (restrictCubes 13 w)] at h₂
    exact hbad (represented_of_positive hs (by linarith [hlower n hnD h6 hloc hout.2]))
  calc
    _ ≤ (L ∪ R ∪ E).card := Finset.card_le_card cover
    _ ≤ (L ∪ R).card + E.card := Finset.card_union_le _ _
    _ ≤ L.card + R.card + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 21 * B := by omega


/-- A power saving for the sieve comparison and the model gives the same exponent for the
frozen statement. Both analytic estimates are explicit inputs to this reduction. -/
theorem of_block_estimates {δ C : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 < C)
    (h : ∀ X : ℕ, T ≤ X → ∃ B : ℕ,
      (B : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) ∧ BlockEstimate (Finset.Icc X (2 * X)) B) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => Nat.mod n 6=4 ∧ (∃ a b : ℕ, a<91 ∧ b<91 ∧ (a*(a+2)*b*(b+2)).Coprime 91 ∧ Nat.mod (a+b) 91=Nat.mod n 91 ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod a 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod b 13)) ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod p 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod q 13)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  refine ⟨δ, 21 * C, hδ, hδ₁, by positivity, T, ?_⟩
  intro X hX
  obtain ⟨B, hB, hb⟩ := h X hX
  have hcard : (((Finset.Icc X (2 * X)).filter
      (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card : ℝ) ≤ 21 * (B : ℝ) := by
    exact_mod_cast exception_card_le hb
  exact hcard.trans (by linarith only [hB] : 21 * (B : ℝ) ≤ (21 * C) * (X : ℝ) ^ (1 - δ))

namespace RoughModel

open Finset
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

private def fourRoots (n d : ℕ) : Finset (ZMod d) := {0, -2, (n : ZMod d), (n : ZMod d) + 2}

/-- Bad left-summand residues for the four linear forms, including both cube restrictions. -/
def bad (n d : ℕ) : Finset (ZMod d) :=
  if h : d = 7 then h.symm ▸ (cubicUnitClasses 7 n)ᶜ
  else if h : d = 13 then h.symm ▸ ((cubicUnitClasses 13 n).map
    (Equiv.subLeft (n : ZMod 13)).toEmbedding)ᶜ
  else fourRoots n d

def density (n p : ℕ) : ℝ := ((bad n p).card : ℝ) / p

private theorem fourRoots_card (n d : ℕ) : (fourRoots n d).card ≤ 4 := by
  unfold fourRoots
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two 1)) 1)

private theorem weight_bounds {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    0 ≤ density n p ∧ density n p ≤ 12 / 13 ∧ density n p ≤ 13 / (p : ℝ) := by
  have hn7 : (n : ZMod 7) ≠ 6 := by
    have h := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
    simp only [mem_insert, mem_singleton] at h
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  have hmod6 : Nat.ModEq 6 n 4 := h6
  have hcard : (bad n p).card < p ∧ (bad n p).card ≤ 13 := by
    by_cases h7 : p = 7
    · subst p
      have hs := (density_seven n hn7).1
      simp only [bad, dite_eq_left, card_compl, ZMod.card]
      omega
    by_cases h13 : p = 13
    · subst p
      have hs := (density_thirteen n).1
      simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, card_compl, card_map, ZMod.card]
      omega
    rw [bad, dite_eq_right h7, dite_eq_right h13]
    have h4 := fourRoots_card n p
    refine ⟨?_, by omega⟩
    by_cases hp4 : 4 < p
    · omega
    have hor : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> norm_num at *
    rcases hor with rfl | rfl
    · have he : (n : ZMod 2) = 0 := ((ZMod.natCast_eq_natCast_iff n 4 2).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
    · have he : (n : ZMod 3) = 1 := ((ZMod.natCast_eq_natCast_iff n 4 3).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  refine ⟨by positivity, ?_, div_le_div_of_nonneg_right (by exact_mod_cast hcard.2) hpos.le⟩
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have hk : (bad n p).card + 1 ≤ p := hcard.1
  by_cases hp13 : p ≤ 13
  · exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)
  · by_cases h : p = 7 ∨ p = 13
    · omega
    have h4 : (bad n p).card ≤ 4 := by
      simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
    exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)

private theorem simultaneous_classes (A : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ R : Finset (ZMod (∏ p ∈ s, p)),
      R.card = ∏ p ∈ s, (A p).card ∧
      ∀ k : ℕ, (k : ZMod (∏ p ∈ s, p)) ∈ R ↔ ∀ p ∈ s, (k : ZMod p) ∈ A p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, false_implies, forall_const, iff_true]
    exact ⟨univ, by simp, fun _ => mem_univ _⟩
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    obtain ⟨R, hR, hmem⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    let d := ∏ q ∈ s, q
    have cop : p.Coprime d := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr
        (fun he => hps (he ▸ hq)))
    rw [prod_insert (f := fun q : ℕ => q) hps, prod_insert (f := fun q => (A q).card) hps]
    let e := ZMod.chineseRemainder cop
    refine ⟨((A p ×ˢ R).map e.symm.toEquiv.toEmbedding), by simp [hR], ?_⟩
    intro k
    rw [mem_map_equiv]
    change e (k : ZMod (p*d)) ∈ A p ×ˢ R ↔ _
    rw [map_natCast, mem_product, forall_mem_insert]
    exact and_congr_right (fun _ => hmem k)

private theorem interval_discrepancy (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) (R : Finset (ZMod d)) :
    |(((Icc a b).filter (fun x : ℕ => (x : ZMod d) ∈ R)).card : ℝ) -
      ((b-a+1 : ℕ) : ℝ) * R.card / d| ≤ R.card := by
  let : NeZero d := ⟨hd.ne'⟩
  let C := fun r : ZMod d => (((Icc a b).filter (fun x : ℕ => (x : ZMod d) = r)).card : ℝ)
  let L : ℝ := (b-a+1 : ℕ)
  have h (r : ZMod d) : |C r - L / d| ≤ 1 := by
    have he (x : ℕ) : (x : ZMod d) = r ↔ Nat.ModEq d x r.val := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simpa only [C, L, he] using
      Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc d r.val a b hd hab
  have hsum := sum_card_fiberwise_eq_card_filter (Icc a b) R (fun x : ℕ => (x : ZMod d))
  rw [← hsum, Nat.cast_sum]
  change |(∑ r ∈ R, C r) - L * R.card / d| ≤ R.card
  rw [show L * R.card / d = ∑ _r ∈ R, L / d by simp; ring, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => h r)).trans_eq (by simp))

private theorem intersection_discrepancy (a b n : ℕ) (hab : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) s -
      ((b-a+1 : ℕ) : ℝ) * ∏ p ∈ s, density n p| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p h => (hs p h).pos
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hm⟩ := simultaneous_classes (bad n) s hs
  have bound := interval_discrepancy a b d hab hd R
  have hcap : R.card ≤ d := (card_le_univ R).trans_eq (ZMod.card d)
  have hw : (∏ p ∈ s, density n p) = (R.card : ℝ) / d := by
    simp only [density, prod_div_distrib, hR, d, Nat.cast_prod]
  rw [hw, ← mul_div_assoc]
  simpa only [intersectionCount, hm, d] using bound.trans (by exact_mod_cast hcap : (R.card : ℝ) ≤ d)

private theorem gap_exp {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 12 / 13) :
    -x - 13 * x ^ 2 ≤ Real.log (1-x) := by
  have ht : 0 < 1-x := by linarith
  have hle : (1-x)⁻¹ ≤ 13 := (inv_le_comm₀ ht (by norm_num : (0:ℝ) < 13)).mpr (by linarith)
  have he := inv_mul_cancel₀ ht.ne'
  have hsq := mul_le_mul_of_nonneg_right hle (sq_nonneg x)
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos ht)
  nlinarith [congrArg (fun t : ℝ => t * x) he]

private theorem block_controls (n z : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 2 ≤ z) (j : ℕ) :
    (∑ p ∈ FareyBrun.blocks 1 z j, density n p) ≤ 52 ∧
    Real.exp (-676) ≤ ∏ p ∈ FareyBrun.blocks 1 z j, (1-density n p) := by
  let P := FareyBrun.blocks 1 z j
  have hw (p : ℕ) (hp : p ∈ P) := weight_bounds (FareyBrun.blocks_prime 1 z j p hp) h6 hc
  have hsum : (∑ p ∈ P, density n p) ≤ 52 := calc
    _ ≤ ∑ p ∈ P, (13/2 : ℝ) * (2/(p:ℝ)) := sum_le_sum (fun p hp =>
      (hw p hp).2.2.trans_eq (by ring))
    _ = (13/2 : ℝ) * ∑ p ∈ P, 2/(p:ℝ) := (mul_sum ..).symm
    _ ≤ 52 := by linarith [FareyBrun.block_mass 1 z j hz]
  refine ⟨hsum, ?_⟩
  have hlog (p : ℕ) (hp : p ∈ P) : -13*density n p ≤ Real.log (1-density n p) := by
    have t := hw p hp
    have h := gap_exp t.1 t.2.1
    nlinarith [mul_nonneg t.1 (sub_nonneg.mpr t.2.1)]
  calc
    Real.exp (-676) ≤ Real.exp (∑ p ∈ P, -13*density n p) := by
      rw [← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ Real.exp (∑ p ∈ P, Real.log (1-density n p)) :=
      Real.exp_le_exp.mpr (sum_le_sum hlog)
    _ = _ := by rw [Real.exp_sum]; exact prod_congr rfl (fun p hp => Real.exp_log (by linarith [(hw p hp).2.1]))

private theorem exists_rank : ∃ K : ℕ, ∀ {m : ℕ} (S V : Fin m → ℝ),
    (∀ j, 0 ≤ S j ∧ S j ≤ 52) → (∀ j, Real.exp (-676) ≤ V j) →
    (∑ j, (S j ^ (2 * FareyBrun.rank K j.val + 1) /
      ((2 * FareyBrun.rank K j.val + 1).factorial : ℝ)) / V j) ≤ 1/8 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * Real.exp 104 / Real.exp (-676))
  have htwo : (8 * Real.exp 104 / Real.exp (-676)) ≤ (2:ℝ)^K :=
    hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le)
  refine ⟨K, ?_⟩
  intro m S V hS hV
  let k := fun j : Fin m => 2 * FareyBrun.rank K j.val + 1
  let t := fun i : ℕ => (104:ℝ)^i / (i.factorial : ℝ)
  have hdiv (j : Fin m) : 8 * Real.exp 104 ≤ 2^(k j) * V j := by
    have hidx : K ≤ k j := by dsimp [k, FareyBrun.rank]; omega
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hidx
    exact ((div_le_iff₀ (Real.exp_pos _)).mp htwo).trans
      (mul_le_mul hpow (hV j) (Real.exp_pos _).le (by positivity))
  have hterm (j : Fin m) : (S j ^ k j / ((k j).factorial : ℝ)) / V j ≤ t (k j) / (8 * Real.exp 104) := by
    have hv := (Real.exp_pos _).trans_le (hV j)
    have hfac : (0:ℝ) < (k j).factorial := by positivity
    dsimp [t]
    rw [div_div, div_div, div_le_div_iff₀ (mul_pos hfac hv) (by positivity)]
    have hh := mul_le_mul (pow_le_pow_left₀ (hS j).1 (hS j).2 (k j)) (hdiv j)
      (by positivity : 0 ≤ 8 * Real.exp 104) (by positivity)
    calc
      _ = (S j ^ k j * (8 * Real.exp 104)) * ((k j).factorial : ℝ) := by ring
      _ ≤ (52 ^ k j * (2 ^ k j * V j)) * ((k j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hh hfac.le
      _ = _ := by rw [show (104:ℝ) = 52*2 by norm_num, mul_pow]; ring
  have hinj : Function.Injective k := by
    intro i j hh
    apply Fin.ext
    dsimp [k, FareyBrun.rank] at hh
    omega
  have hsum : ∑ j : Fin m, t (k j) ≤ Real.exp 104 := by
    rw [← sum_image (f := t) (g := k) (hinj.injOn)]
    have hsub : univ.image k ⊆ range (2*(K+m+2)+1) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      apply mem_range.mpr
      dsimp [k, FareyBrun.rank]
      omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [t]; positivity)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) _)
  apply (sum_le_sum (fun j _ => hterm j)).trans
  rw [← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def localProduct (n z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - density n p)

def roughCount (a b n z : ℕ) : ℕ :=
  ((Icc a b).filter fun x : ℕ => ∀ p ∈ FareyBrun.primes z, (x : ZMod p) ∉ bad n p).card

private theorem window_lower : ∃ K : ℕ, ∀ n z a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
    2 ≤ z → a ≤ b →
    ((b-a+1 : ℕ):ℝ) * localProduct n z / 2 -
      (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)) : ℕ):ℝ)^2 ≤ roughCount a b n z := by
  obtain ⟨K, hK⟩ := exists_rank
  refine ⟨K, ?_⟩
  intro n z a b h6 hc hz hab
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 1 z j.val
  let r := fun j : Fin m => FareyBrun.rank K j.val
  let W := z ^ (8*(K+2))
  have hp (j : Fin m) (p : ℕ) (h : p ∈ P j) := FareyBrun.blocks_prime 1 z j.val p h
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 1 z hz
  have hgood : FareyBrun.good 1 z = FareyBrun.primes z := by
    apply filter_true_of_mem
    intro p hp
    exact fun h => (mem_filter.mp hp).2.ne_one (Nat.dvd_one.mp h)
  have hcov : univ.biUnion P = FareyBrun.primes z := (FareyBrun.block_cover 1 z hz).trans hgood
  have htail := hK (fun j : Fin m => ∑ p ∈ P j, density n p)
    (fun j => ∏ p ∈ P j, (1 - density n p))
    (fun j => ⟨sum_nonneg (fun p h => (weight_bounds (hp j p h) h6 hc).1),
      (block_controls n z h6 hc hz j.val).1⟩) (fun j => (block_controls n z h6 hc hz j.val).2)
  have hweight (j : Fin m) (p : ℕ) (h : p ∈ P j) :
      0 ≤ density n p ∧ density n p < 1 :=
    ⟨(weight_bounds (hp j p h) h6 hc).1, lt_of_le_of_lt (weight_bounds (hp j p h) h6 hc).2.1 (by norm_num)⟩
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2*r j+1) :
      ∃ E : ℝ, (choices P k).card * E ≤ (W:ℝ)^2 ∧ ∀ f ∈ choices P k,
      |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) (selected f) -
       ((b-a+1 : ℕ):ℝ) * ∏ j, ∏ p ∈ f j, density n p| ≤ E := by
    have hs (f : Fin m → Finset ℕ) (hf : f ∈ choices P k) : selectedProduct f ≤ W := by
      have hr := FareyBrun.rank_support K P hd (show (1:ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z))
        (fun j p h => (mem_filter.mp h).2.2) k hk hf
      exact_mod_cast hr
    refine ⟨W, ?_, ?_⟩
    · have hcard : ((choices P k).card : ℝ) ≤ W := by exact_mod_cast choices_card_le_of_product_le P hp hd k W hs
      simpa [sq] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) W)
    · intro f hf
      have hw : (∏ p ∈ selected f, density n p) = ∏ j, ∏ p ∈ f j, density n p := by
        apply prod_biUnion
        intro j _ i _ hji
        exact (hd hji).mono (mem_choices.mp hf j).1 (mem_choices.mp hf i).1
      rw [← hw]
      exact (intersection_discrepancy a b n hab (selected f) (selected_primes hp hf)).trans (by exact_mod_cast hs f hf)
  have h := FareyBrun.finite_block_lower (Icc a b) P (fun p x : ℕ => (x:ZMod p) ∈ bad n p)
    r (density n) ((b-a+1 : ℕ):ℝ) ((W:ℝ)^2) (1/8) (by positivity) hweight htail hround
  have hprod : (∏ j, ∏ p ∈ P j, (1-density n p)) = localProduct n z := by
    unfold localProduct
    rw [← hcov, prod_biUnion (hd.set_pairwise _)]
  have hset (x : ℕ) : (∀ j p, p ∈ P j → (x:ZMod p) ∉ bad n p) ↔ ∀ p ∈ FareyBrun.primes z, (x:ZMod p) ∉ bad n p := by
    rw [←hcov]
    simp only [mem_biUnion, mem_univ, true_and]
    aesop
  simp only [hprod, hset, Fintype.card_fin] at h
  have hV : 0 ≤ localProduct n z := prod_nonneg (fun p h => by
    have ht := (weight_bounds (mem_filter.mp h).2 h6 hc).2.1
    linarith)
  have hExp : Real.exp (1/8) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/8:ℝ) ≤ 1)).trans
    (le_of_lt (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3))
  apply le_trans _ h
  dsimp only [m,W]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b-a+1)) hV) (sub_nonneg.mpr hExp)]

def primeSurvival (z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - (p:ℝ)⁻¹)

private theorem survival_pos (z : ℕ) : 0 < primeSurvival z := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

private def eulerConstant : ℝ := Real.exp (-2400 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹)

private theorem prime_factor_lower {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    Real.exp (-2400 * ((p:ℝ)^2)⁻¹) * (1-(p:ℝ)⁻¹)^4 ≤ 1 - density n p := by
  let x := (p:ℝ)⁻¹
  let w := density n p
  have hpos : 0 < x := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hx1 : 0 < 1-x := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨hw0, hw1, hw13⟩ := weight_bounds hp h6 hc
  have hwp : w ≤ 13*x := by simpa [w,x,div_eq_mul_inv] using hw13
  have hw : w ≤ 4*x+169*x^2 := by
    by_cases h : p = 7 ∨ p = 13
    · rcases h with rfl|rfl <;> dsimp [x,w] <;> norm_num at * <;> linarith
    · have h4 : (bad n p).card ≤ 4 := by
        simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
      have hh : w ≤ 4*x := by
        dsimp [w,x,density]
        rw [div_eq_mul_inv]
        gcongr
        exact_mod_cast h4
      linarith [sq_nonneg x]
  have hsq : w^2 ≤ (13*x)^2 := pow_le_pow_left₀ hw0 hwp 2
  have hlog : -2400*x^2 + 4*Real.log (1-x) ≤ Real.log (1-w) := by
    have h1 := gap_exp hw0 hw1
    change -w - 13*w^2 ≤ _ at h1
    nlinarith [Real.log_le_sub_one_of_pos hx1, sq_nonneg x]
  have hE := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1-w)] at hE
  have h4exp : Real.exp (4*Real.log (1-x)) = (1-x)^4 := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hx1]
  rw [h4exp] at hE
  simpa only [x,w,inv_pow] using hE

private theorem euler_lower {n : ℕ} (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (z : ℕ) :
    eulerConstant * (primeSurvival z)^4 ≤ localProduct n z := by
  let P := FareyBrun.primes z
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).sum_le_tsum P (fun _ _ => by positivity)
  have he : eulerConstant ≤ ∏ p ∈ P, Real.exp (-2400 * ((p:ℝ)^2)⁻¹) := by
    rw [← Real.exp_sum, ← mul_sum]
    apply Real.exp_le_exp.mpr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  unfold primeSurvival localProduct
  rw [← prod_pow, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp =>
    prime_factor_lower (mem_filter.mp hp).2 h6 hc

/-- The four-form sieve has the predicted lower order in every sufficiently long interval
at any sufficiently small fixed power cutoff. The lower constant is uniform in the power. -/
theorem power_cutoff_count :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ X : ℕ in Filter.atTop,
      13 ≤ FareyBrun.cut X U ∧ ∀ n a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
      a ≤ b → X ≤ 8*(b-a+1) →
      c * ((b-a+1 : ℕ):ℝ) * primeSurvival (FareyBrun.cut X U)^4 ≤
        roughCount a b n (FareyBrun.cut X U) ∧
      ((b-a+1 : ℕ):ℝ) * localProduct n (FareyBrun.cut X U) / 4 ≤
        roughCount a b n (FareyBrun.cut X U) := by
  obtain ⟨K,hK⟩ := window_lower
  obtain ⟨c,hcpos,hc⟩ := FareyBrun.mertens_weak_floor
  let U₀ := 4096 + 1024*K
  have hU₀ : 0 < U₀ := by dsimp [U₀]; omega
  have he : 0 < eulerConstant := Real.exp_pos _
  refine ⟨U₀,hU₀,eulerConstant/4,by positivity,?_⟩
  intro U hUmin
  have hU : 4096 ≤ U := by dsimp only [U₀] at hUmin; omega
  have hU0 : 0 < U := by omega
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 13
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (32 / (eulerConstant*c^4))
  filter_upwards [hcut, hlarge, FareyBrun.count_eventually, Filter.eventually_ge_atTop (2:ℕ)]
    with X hz0 hlarge hblock hX
  let z := FareyBrun.cut X U
  have hz : 13 ≤ z := Nat.le_floor hz0
  refine ⟨hz, ?_⟩
  intro n a b h6 hloc hab hlength
  have hzX : z ≤ X := (FareyBrun.cut_le_sqrt X U (by omega) (by omega)).trans (Nat.sqrt_le_self _)
  have hXpos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hW : ((z^(8*(K+2)):ℕ):ℝ) ≤ (X:ℝ)^(1/16:ℝ) := by
    apply le_trans _ (FareyBrun.support_cut (by omega : 1≤X) hU)
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0<z)
      (by dsimp only [U₀] at hUmin; omega : 8*(K+2) ≤ 8*(U/1024+2))
  have hrem : (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)):ℕ):ℝ)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    apply (mul_le_mul (hblock z (by omega) hzX) (pow_le_pow_left₀ (by positivity) hW 2)
      (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hXpos.le, ← Real.rpow_add hXpos]
    norm_num
  have hsurv := pow_le_pow_left₀ (by positivity) (hc X z hX hzX) 4
  change (c*(X:ℝ)^(-(1/16):ℝ))^4 ≤ primeSurvival z ^ 4 at hsurv
  rw [mul_pow, ← Real.rpow_mul_natCast hXpos.le] at hsurv
  norm_num at hsurv
  have hlen : (X:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlength
  have hratio : 32 * (X:ℝ)^(1/4:ℝ) ≤ (eulerConstant*c^4) * (X:ℝ)^(3/4:ℝ) := by
    change 32/(eulerConstant*c^4) ≤ (X:ℝ)^(1/2:ℝ) at hlarge
    have h := (div_le_iff₀ (by positivity : 0 < eulerConstant*c^4)).mp hlarge
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/4:ℝ))
    rwa [mul_right_comm, ← Real.rpow_add hXpos, show (1/2:ℝ)+1/4=3/4 by norm_num,
      mul_comm _ (eulerConstant*c^4)] at hm
  have hmain : (X:ℝ)^(1/4:ℝ) ≤ eulerConstant/4 * ((b-a+1 : ℕ):ℝ) * primeSurvival z^4 := by
    have hxp : (X:ℝ)^(3/4:ℝ) = X * (X:ℝ)^(-(1/4):ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hXpos.ne']
      norm_num
    rw [hxp] at hratio
    have hm := mul_le_mul hlen hsurv (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm he.le]
  have hd := euler_lower h6 hloc z
  have hs := hK n z a b h6 hloc (by omega) hab
  have hV := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (b-a+1))
  constructor <;> nlinarith only [hmain, hV, hs, hrem]


/-- The same small primes are removed from each of the two forms in one summand. -/
def Sifted (z k : ℕ) : Prop :=
  ∀ d ∈ FareyBrun.primes z, (k : ZMod d) ≠ 0 ∧ (k : ZMod d) + 2 ≠ 0

def modelWeight (N z k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Sifted z k then (primeSurvival z)⁻¹^2 else 0

private theorem sifted_pair {p q z : ℕ} (hz : 13 ≤ z)
    (hh : ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad (p+q) d) :
    Sifted z p ∧ Sifted z q ∧ Cube 7 p ∧ Cube 13 q := by
  have hp7 : 7 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hp13 : 13 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hg7 : (p : ZMod 7) ∈ cubicUnitClasses 7 (p+q) := by
    simpa only [bad, dite_eq_left, notMem_compl, Nat.cast_add] using hh 7 hp7
  have hg13 : (q : ZMod 13) ∈ cubicUnitClasses 13 (p+q) := by
    have h := hh 13 hp13
    simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, notMem_compl,
      mem_map_equiv, Nat.cast_add] at h
    have he : (Equiv.subLeft ((p:ZMod 13)+q)).symm p = q :=
      (Equiv.symm_apply_eq _).mpr (by simp [Equiv.subLeft_apply])
    simpa only [he] using h
  obtain ⟨hu7, hcube7⟩ := mem_cubicUnitClasses.mp hg7
  obtain ⟨hu13, hcube13⟩ := mem_cubicUnitClasses.mp hg13
  have hu (d : ℕ) (hd : d ∈ FareyBrun.primes z) :
      ((p : ZMod d) ≠ 0 ∧ (p : ZMod d)+2 ≠ 0) ∧
      ((q : ZMod d) ≠ 0 ∧ (q : ZMod d)+2 ≠ 0) := by
    by_cases h : d = 7
    · subst d
      simpa [unitClasses, and_assoc] using hu7
    by_cases h' : d = 13
    · subst d
      simpa [unitClasses, and_assoc, and_left_comm, and_comm] using hu13
    have hgood := hh d hd
    simp only [bad, dite_eq_right h, dite_eq_right h', fourRoots, mem_insert, mem_singleton,
      Nat.cast_add, not_or] at hgood
    refine ⟨⟨hgood.1, fun e => hgood.2.1 (eq_neg_iff_add_eq_zero.mpr e)⟩,
      ⟨fun e => hgood.2.2.1 (by rw [e,add_zero]),
       fun e => hgood.2.2.2 (by rw [add_assoc,e,add_zero])⟩⟩
  exact ⟨fun d hd => (hu d hd).1, fun d hd => (hu d hd).2, hcube7, hcube13⟩

private theorem count_le_conv {N n z a b : ℕ} (hz : 13 ≤ z)
    (hwindow : ∀ p ∈ Icc a b, p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N) :
    (roughCount a b n z : ℝ) * (primeSurvival z)⁻¹^4 ≤
      convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n := by
  let S := (Icc a b).filter fun p : ℕ => ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad n d
  let F := fun p q => restrictCubes 7 (modelWeight N z) p * restrictCubes 13 (modelWeight N z) q
  have hs : S ⊆ range n.succ := fun p hp => mem_range.mpr (Nat.lt_succ_of_le
    (hwindow p (mem_filter.mp hp).1).1)
  have term (p : ℕ) (hp : p ∈ S) : F p (n-p) = (primeSurvival z)⁻¹^4 := by
    obtain ⟨hmem, hgood⟩ := mem_filter.mp hp
    obtain ⟨hpn, hp1, hp2, hq1, hq2⟩ := hwindow p hmem
    have hn : p + (n-p) = n := by omega
    obtain ⟨hsp,hsq,hcp,hcq⟩ := sifted_pair (p:=p) (q:=n-p) hz (by simpa only [hn] using hgood)
    simp only [F,restrictCubes, ite_eq_left hcp, ite_eq_left hcq, modelWeight,
      ite_eq_left (And.intro hp1 (And.intro hp2 hsp)), ite_eq_left (And.intro hq1 (And.intro hq2 hsq))]
    ring
  have hnonneg (d k : ℕ) : 0 ≤ restrictCubes d (modelWeight N z) k := by
    unfold restrictCubes modelWeight
    split_ifs <;> positivity
  change (S.card:ℝ) * _ ≤ ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, F t.1 t.2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  calc
    _ = ∑ _p ∈ S, (primeSurvival z)⁻¹^4 := by simp
    _ = ∑ p ∈ S, F p (n-p) := sum_congr rfl fun p hp => (term p hp).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => mul_nonneg (hnonneg 7 p) (hnonneg 13 (n-p))

/-- The normalized rough-pair model has a positive linear convolution on every
locally admissible target in the central window. The second bound keeps its local factors. -/
theorem model_convolution_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let z := FareyBrun.cut N U
      let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
      c * N ≤ conv ∧ (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv := by
  obtain ⟨U₀,hU₀,c,hc,hs⟩ := power_cutoff_count
  refine ⟨U₀,hU₀,c/8,by positivity,?_⟩
  intro U hU
  filter_upwards [hs U hU, Filter.eventually_ge_atTop (96:ℕ)] with N hN h96
  intro n hn₁ hn₂ h6 hcompat
  let a := n/2-N/12
  let b := n/2+N/12
  let z := FareyBrun.cut N U
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hlen : N ≤ 8*(b-a+1) := by dsimp [a,b]; omega
  have hwin (p : ℕ) (hp : p ∈ Icc a b) :
      p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hp
    dsimp only [a,b] at h₁ h₂
    omega
  have hp := count_le_conv hN.1 hwin
  obtain ⟨hcount,hfactor⟩ := hN.2 n a b h6 hcompat hab hlen
  have hl : (N:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlen
  have hV := survival_pos z
  have hloc := (mul_pos (Real.exp_pos _) (pow_pos hV 4)).le.trans (euler_lower h6 hcompat z)
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hV 4)]
    nlinarith only [hcount, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc.le)
      (pow_pos hV 4).le]
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (pow_pos hV 4)).mpr
    have hm : (N:ℝ) * localProduct n z ≤ roughCount a b n z * 32 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl hloc, hfactor]
    nlinarith only [mul_le_mul_of_nonneg_right hm (pow_pos hV 4).le]

private def discriminantPart (n : ℕ) := n*(n+2)*(n+4)

def ordinaryFactor (n p : ℕ) : ℝ :=
  (1-((fourRoots n p).card:ℝ)/p) / (1-(p:ℝ)⁻¹)^4

def finiteSeries (n Y : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes Y, ordinaryFactor n p

private theorem numerator_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ 1-((fourRoots n p).card:ℝ)/p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : (fourRoots n p).card ≤ p := by simpa using (card_le_univ (fourRoots n p))
  rw [sub_nonneg, div_le_one (by exact_mod_cast hp.pos)]
  exact_mod_cast h

private theorem factor_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 ≤ ordinaryFactor n p :=
  div_nonneg (numerator_nonneg hp n) (by positivity)

private theorem distinct_roots {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : (fourRoots n p).card = 4 := by
  simp only [discriminantPart,hp.dvd_mul,not_or] at hD
  have hn : (n:ZMod p) ≠ 0 := fun e => hD.1.1 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hn2 : (n:ZMod p)+2 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+2) p)).mpr hD.1.2)
  have hn4 : (n:ZMod p)+4 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+4) p)).mpr hD.2)
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hd : ¬p ∣ 2 := fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e)
    exact (not_congr (ZMod.natCast_eq_zero_iff 2 p)).mpr hd
  have h₀ : (0:ZMod p) ≠ -2 := fun e => h₂ (by linear_combination e)
  have h₁ : (-2:ZMod p) ≠ n := fun e => hn2 (by linear_combination -e)
  have h₃ : (-2:ZMod p) ≠ (n:ZMod p)+2 := fun e => hn4 (by linear_combination -e)
  have h₄ : (n:ZMod p) ≠ (n:ZMod p)+2 := fun e => h₂ (by linear_combination -e)
  simp [fourRoots,card_insert_of_notMem,h₀,hn.symm,hn2.symm,h₁,h₃,h₄]

private theorem generic_factor_le_one {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : ordinaryFactor n p ≤ 1 := by
  let x := (p:ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [ordinaryFactor,distinct_roots hp hp5 hD,div_le_one (pow_pos (sub_pos.mpr hx1) 4)]
  change 1-(4:ℝ)/p ≤ (1-x)^4
  rw [div_eq_mul_inv]
  change 1-4*x ≤ (1-x)^4
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1.le), sq_nonneg (x^2),sq_nonneg x]

private theorem factor_le_exp {p z : ℕ} (hz : 13 ≤ z) (hzp : z < p) (n : ℕ) :
    ordinaryFactor n p ≤ Real.exp (8/(z:ℝ)) := by
  let x := (p:ℝ)⁻¹
  have hzp' : (z:ℝ) < p := by exact_mod_cast hzp
  have hz' : (13:ℝ) ≤ z := by exact_mod_cast hz
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h13 : x ≤ 1/13 := by
    simpa only [x,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13) (hz'.trans hzp'.le)
  have hv : 0 < 1-x := by linarith
  have hl := gap_exp hx (by linarith : x ≤ 12/13)
  have h₁ : -4*Real.log (1-x) ≤ 8/(z:ℝ) := by
    have hxz : x ≤ 1/(z:ℝ) := by
      simpa only [x,one_div] using one_div_le_one_div_of_le (by linarith : (0:ℝ)<z) hzp'.le
    linarith [mul_le_mul_of_nonneg_right h13 hx,show (8:ℝ)/z=8*(1/z) by ring]
  have hpow : ((1-x)^4)⁻¹ ≤ Real.exp (8/(z:ℝ)) := by
    have he := Real.exp_le_exp.mpr h₁
    rw [show -4*Real.log (1-x) = -(4*Real.log (1-x)) by ring,Real.exp_neg,
      show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hv] at he
    exact he
  apply le_trans _ hpow
  unfold ordinaryFactor
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

private theorem large_prime_count {N U n : ℕ} (hN : 8 ≤ N) (hU : 0 < U)
    (hn : 0 < n) (hn' : n ≤ 2*N) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, FareyBrun.cut N U < p ∧ p.Prime ∧ p ∣ discriminantPart n) :
    Q.card ≤ 6*U := by
  let z := FareyBrun.cut N U
  have hD : 0 < discriminantPart n := by unfold discriminantPart; positivity
  have hsub : Q ⊆ (discriminantPart n).primeFactors := fun p hp =>
    (hQ p hp).2.1.mem_primeFactors (hQ p hp).2.2 hD.ne'
  have hprod : (z+1)^Q.card ≤ ∏ p ∈ Q, p := by
    calc
      _ = ∏ _p ∈ Q, (z+1) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.succ_le_of_lt (hQ p hp).1
  have hdiv := (prod_dvd_prod_of_subset Q _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hDupper : discriminantPart n ≤ N^6 := by
    have hb : n+4 ≤ N^2 := by nlinarith [Nat.mul_le_mul_right N (by omega : 4 ≤ N)]
    calc
      n*(n+2)*(n+4) ≤ N^2*N^2*N^2 := by gcongr <;> omega
      _ = _ := by ring
  have hcut : N < (z+1)^U := by
    have ht := Nat.lt_floor_add_one ((N:ℝ)^(1/(U:ℝ)))
    have h := pow_lt_pow_left₀ ht (by positivity) hU.ne'
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hU.ne'] at h
    dsimp only [z,FareyBrun.cut]
    rw [one_div]
    exact_mod_cast h
  by_contra! h
  have hpow : N^6 < (z+1)^(6*U) := by
    rw [Nat.mul_comm 6 U,pow_mul]
    exact Nat.pow_lt_pow_left hcut (by decide)
  have he := (Nat.pow_le_pow_right (by omega : 0<z+1) h.le).trans
    (hprod.trans ((Nat.le_of_dvd hD hdiv).trans hDupper))
  omega

private theorem primes_mono {z Y : ℕ} (h : z ≤ Y) : FareyBrun.primes z ⊆ FareyBrun.primes Y := by
  intro p hp
  obtain ⟨hI,hp⟩ := mem_filter.mp hp
  have hi := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1,hi.2.trans h⟩,hp⟩

private theorem large_divisor_range {p z Y : ℕ} (h : p ∈ FareyBrun.primes Y \ FareyBrun.primes z) :
    z < p ∧ p.Prime := by
  obtain ⟨hy,hz⟩ := mem_sdiff.mp h
  have hp := (mem_filter.mp hy).2
  exact ⟨lt_of_not_ge (fun hle => hz (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩)),hp⟩

private theorem masked_series {n z : ℕ} (hz : 13 ≤ z) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    finiteSeries n z ≤ 169 * (localProduct n z / primeSurvival z^4) := by
  let P := FareyBrun.primes z
  let u := fun p : ℕ => 1-((fourRoots n p).card:ℝ)/p
  let mask := fun p : ℕ => (if p=7 then 13 else 1 : ℝ)*(if p=13 then 13 else 1 : ℝ)
  have h7 : 7 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have h13 : 13 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hm : ∏ p ∈ P, mask p = 169 := by
    simp only [mask,prod_mul_distrib,prod_ite_eq',ite_eq_left h7,ite_eq_left h13]
    norm_num
  have h (p : ℕ) (hp : p ∈ P) : u p ≤ mask p * (1-density n p) := by
    have hw := (weight_bounds (mem_filter.mp hp).2 h6 hc).2.1
    have hu : u p ≤ 1 := sub_le_self _ (by positivity)
    by_cases heq : p=7 ∨ p=13
    · rcases heq with rfl|rfl <;> norm_num [mask] <;> linarith
    · obtain ⟨h₁,h₂⟩ := not_or.mp heq
      simp [u,mask,density,bad,h₁,h₂]
  have hprod := prod_le_prod₀ (s:=P) (fun p hp => numerator_nonneg (mem_filter.mp hp).2 n) h
  rw [prod_mul_distrib,hm] at hprod
  unfold finiteSeries ordinaryFactor
  rw [prod_div_distrib,prod_pow]
  change (∏ p ∈ P, u p)/primeSurvival z^4 ≤ _
  calc
    _ ≤ (169 * localProduct n z) / primeSurvival z^4 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

private theorem series_upper {N U n Y : ℕ} (hN : 8 ≤ N) (hU : 0 < U) (hn : 0 < n)
    (hn' : n ≤ 2*N) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 13 ≤ FareyBrun.cut N U) (hzU : 48*U ≤ FareyBrun.cut N U)
    (hzY : FareyBrun.cut N U ≤ Y) :
    finiteSeries n Y ≤ (Real.exp 1 * 169) *
      (localProduct n (FareyBrun.cut N U) / primeSurvival (FareyBrun.cut N U)^4) := by
  let z := FareyBrun.cut N U
  let R := FareyBrun.primes Y \ FareyBrun.primes z
  let Q := R.filter fun p => p ∣ discriminantPart n
  have hcard : Q.card ≤ 6*U := large_prime_count hN hU hn hn' Q (by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := large_divisor_range hr
    exact ⟨h₁,h₂,hd⟩)
  have htail : ∏ p ∈ R, ordinaryFactor n p ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ p ∈ R, (if p ∈ Q then Real.exp (8/(z:ℝ)) else 1) := by
        apply prod_le_prod₀ (fun p hp => factor_nonneg (large_divisor_range hp).2 n)
        intro p hp
        obtain ⟨hzp,hprime⟩ := large_divisor_range hp
        by_cases hq : p ∈ Q
        · rw [ite_eq_left hq]
          exact factor_le_exp hz hzp n
        · rw [ite_eq_right hq]
          exact generic_factor_le_one hprime (by dsimp only [z] at hzp; omega)
            (fun hd => hq (mem_filter.mpr ⟨hp,hd⟩))
      _ = Real.exp ((Q.card:ℝ)*(8/(z:ℝ))) := by
        rw [prod_ite_mem,inter_eq_right.mpr (filter_subset ..),prod_const,← Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc,div_le_one (by exact_mod_cast (by dsimp [z]; omega : 0<z))]
        exact_mod_cast (by dsimp only [z]; omega : Q.card*8 ≤ z)
  have hpos : 0 ≤ finiteSeries n z := prod_nonneg fun p hp => factor_nonneg (mem_filter.mp hp).2 n
  calc
    _ = (∏ p ∈ R, ordinaryFactor n p) * finiteSeries n z := (prod_sdiff (primes_mono hzY)).symm
    _ ≤ Real.exp 1 * (169 * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul htail (masked_series hz h6 hc) hpos (Real.exp_pos _).le
    _ = _ := by ring

/-- Beyond n+5 the unmasked local factors lie in the unit interval. -/
def singularSeries (n : ℕ) : ℝ := ⨅ j : ℕ, finiteSeries n (n+5+j)

private theorem series_bounded (n : ℕ) : BddBelow (Set.range (fun j : ℕ => finiteSeries n (n+5+j))) :=
  ⟨0,fun _ ⟨_,h⟩ => h ▸ prod_nonneg (fun _ hp => factor_nonneg (mem_filter.mp hp).2 n)⟩

theorem series_converges {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun j : ℕ => finiteSeries n (n+5+j)) Filter.atTop (nhds (singularSeries n)) := by
  apply tendsto_atTop_ciInf _ (series_bounded n)
  intro i j hij
  let P := FareyBrun.primes (n+5+i)
  let Q := FareyBrun.primes (n+5+j)
  have hsub : P ⊆ Q := primes_mono (by omega)
  exact prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => factor_nonneg (mem_filter.mp hp).2 n)
    (fun p hp ho => by
      obtain ⟨hlt,hp'⟩ := large_divisor_range (mem_sdiff.mpr ⟨hp,ho⟩ : p ∈ Q \ P)
      apply generic_factor_le_one hp' (by omega)
      simp only [discriminantPart,hp'.dvd_mul,not_or]
      exact ⟨⟨fun h => (by omega : ¬p ≤ n) (Nat.le_of_dvd hn h),
        fun h => (by omega : ¬p ≤ n+2) (Nat.le_of_dvd (by omega) h)⟩,
        fun h => (by omega : ¬p ≤ n+4) (Nat.le_of_dvd (by omega) h)⟩)

/-- The central model dominates the completed ordinary singular series, uniformly
in the admissible target and with the cubic masks on opposite summands. -/
theorem model_singular_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let m := modelWeight N (FareyBrun.cut N U)
      (N:ℝ)*(1+singularSeries n) ≤ C * convolution (restrictCubes 7 m) (restrictCubes 13 m) n := by
  obtain ⟨U₀,hU₀,c,hc,h⟩ := model_convolution_lower
  let A := Real.exp 1 * 169
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨U₀,hU₀,1/c+32*A,by positivity,?_⟩
  intro U hUmin
  have hU := hU₀.trans_le hUmin
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((48*U+13 : ℕ):ℝ)
  filter_upwards [h U hUmin,hcut,Filter.eventually_ge_atTop (8:ℕ)] with N hN hz h8
  intro n hlo hhi h6 hadm
  let z := FareyBrun.cut N U
  let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
  have hz' : 48*U+13 ≤ z := Nat.le_floor hz
  have hs := (ciInf_le (series_bounded n) z).trans (series_upper (Y:=n+5+z) h8 hU
    (by omega) (by omega) h6 hadm (by omega) (by omega) (by omega))
  change singularSeries n ≤ A * (localProduct n z / primeSurvival z^4) at hs
  obtain ⟨hlin,hrel⟩ := hN n hlo hhi h6 hadm
  change c * N ≤ conv at hlin
  change (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv at hrel
  have h₁ : (N:ℝ) ≤ conv/c := (le_div_iff₀ hc).mpr (by linarith)
  have h₂ : (N:ℝ)*singularSeries n ≤ 32*A*conv := calc
    _ ≤ (N:ℝ) * (A * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (32*A) * ((N:ℝ) * localProduct n z / (32*primeSurvival z^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrel (by positivity)
  change (N:ℝ)*(1+singularSeries n) ≤ (1/c+32*A)*conv
  rw [div_eq_mul_inv] at h₁
  rw [one_div]
  nlinarith only [h₁,h₂]

end RoughModel

namespace ChenSieve

open Finset

def squareHit (z k : ℕ) : Prop := ∃ p : ℕ, z < p ∧ p.Prime ∧ p^2 ∣ k

/-- A switched triple, with its smallest factor in the indicated interval. -/
def triple (lo hi y k : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ lo < a ∧ a ≤ hi ∧
    a ≤ b ∧ y < b ∧ b ≤ c ∧ k = a*b*c

def medium (y k : ℕ) := k.primeFactors.filter (· ≤ y)

def signedWeight (z y k : ℕ) : ℝ :=
  if ∀ p ∈ k.primeFactors, z < p then
    1 - ((medium y k).card : ℝ)/2 - (if triple z y y k then 1/2 else 0) -
      (if triple y k y k then 1 else 0) else 0

private theorem split_factors {k : ℕ} (hk : 2 < k.primeFactorsList.length) :
    ∃ a b c t, k.primeFactorsList = a::b::c::t := by
  cases h : k.primeFactorsList with
  | nil => simp [h] at hk
  | cons a l =>
    cases l with
    | nil => simp [h] at hk
    | cons b l =>
      cases l with
      | nil => simp [h] at hk
      | cons c t => exact ⟨a,b,c,t,rfl⟩

/-- The shifted almost-prime indicator dominates the finite Chen sieve after the
large square divisors are counted. Multiplicities are retained in the indicator. -/
theorem signed_le_indicator {z y k : ℕ} (hk : 0 < k) (hsize : k ≤ z*y^3) :
    signedWeight z y k ≤ (if k.primeFactorsList.length ≤ 2 then 1 else 0) +
      (if squareHit z k then 1 else 0) := by
  have h₁ : 0 ≤ (if triple z y y k then 1/2 else 0 : ℝ) := by split <;> norm_num
  have h₂ : 0 ≤ (if triple y k y k then 1 else 0 : ℝ) := by split <;> norm_num
  have hm : 0 ≤ ((medium y k).card : ℝ) := by positivity
  have hE : 0 ≤ (if squareHit z k then 1 else 0 : ℝ) := by split <;> norm_num
  unfold signedWeight
  split
  next hrough =>
    by_cases hl : k.primeFactorsList.length ≤ 2
    · rw [ite_eq_left hl]
      linarith
    rw [ite_eq_right hl, zero_add]
    by_cases hs : squareHit z k
    · rw [ite_eq_left hs]; linarith
    rw [ite_eq_right hs]
    have hsf : Squarefree k := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hd
      have hpk := (dvd_mul_right p p).trans hd
      exact hs ⟨p,hrough p (hp.mem_primeFactors hpk hk.ne'),hp,by simpa [sq] using hd⟩
    obtain ⟨a,b,c,t,hf⟩ := split_factors (by omega : 2 < k.primeFactorsList.length)
    have member (p : ℕ) (h : p ∈ a::b::c::t) : p ∈ k.primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hf ▸ h)
    have ha := member a (by simp)
    have hb := member b (by simp)
    have hc := member c (by simp)
    have hord := (Nat.primeFactorsList_sorted k).pairwise
    rw [hf] at hord
    simp only [List.pairwise_cons] at hord
    have hab : a ≤ b := hord.1 b (by simp)
    have hbc : b ≤ c := hord.2.1 c (by simp)
    have hne : a ≠ b := by
      have hd := hsf.nodup_primeFactorsList
      rw [hf] at hd
      exact fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    by_cases hby : b ≤ y
    · have hpair : ({a,b} : Finset ℕ) ⊆ medium y k := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_filter.mpr ⟨ha,hab.trans hby⟩
        · obtain rfl := mem_singleton.mp hp
          exact mem_filter.mpr ⟨hb,hby⟩
      have hcard : 2 ≤ (medium y k).card := by simpa [hne] using card_le_card hpair
      have hh : (2:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    have hza := hrough a ha
    have hproduct := Nat.prod_primeFactorsList hk.ne'
    rw [hf] at hproduct
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons d ts =>
        have hcd : c ≤ d := hord.2.2.1 d (by simp)
        have hdvd : a*b*c*d ∣ k := ⟨ts.prod, by simpa [Nat.mul_assoc] using hproduct.symm⟩
        have hzlt : z*y^3 < a*b*c*d := calc
          z*y^3 = z*y*y*y := by ring
          _ ≤ z*b*c*d := by gcongr <;> omega
          _ < a*b*c*d := by
            have hbp := (Nat.prime_of_mem_primeFactors hb).pos
            have hcp := (Nat.prime_of_mem_primeFactors hc).pos
            have hdp : 0 < d := by omega
            gcongr
        exact False.elim (hzlt.not_ge ((Nat.le_of_dvd hk hdvd).trans hsize))
    subst t
    have heq : k = a*b*c := by simpa [Nat.mul_assoc] using hproduct.symm
    have hpA := Nat.prime_of_mem_primeFactors ha
    have hpB := Nat.prime_of_mem_primeFactors hb
    have hpC := Nat.prime_of_mem_primeFactors hc
    by_cases hay : a ≤ y
    · have htr : triple z y y k := ⟨a,b,c,hpA,hpB,hpC,hza,hay,hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      have hcard : 0 < (medium y k).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hay⟩⟩
      have hh : (1:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    · have htr : triple y k y k := ⟨a,b,c,hpA,hpB,hpC,by omega,Nat.le_of_mem_primeFactors ha,
        hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      linarith
  next =>
    split_ifs <;> norm_num

/-- Large square divisors in a positive initial interval have total mass at most M/z. -/
theorem squareHit_card {M z : ℕ} (hz : 0 < z) (hzM : z ≤ M) :
    (((range M.succ).filter fun k => k ≠ 0 ∧ squareHit z k).card : ℝ) ≤ (M:ℝ)/z := by
  let A := fun p : ℕ => (range M.succ).filter fun k => k ≠ 0 ∧ p^2 ∣ k
  have hsub : (range M.succ).filter (fun k => k ≠ 0 ∧ squareHit z k) ⊆
      (Ioc z M).biUnion A := by
    intro k hk
    obtain ⟨hkM,hk₀,p,hzp,hp,hd⟩ := mem_filter.mp hk
    have hpk : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk₀) hpk
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hzp,hle.trans (Nat.le_of_lt_succ (mem_range.mp hkM))⟩,
      mem_filter.mpr ⟨hkM,hk₀,hd⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le (s:=Ioc z M) (t:=A))
  calc
    _ ≤ ∑ p ∈ Ioc z M, ((A p).card : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr hcard
    _ ≤ ∑ p ∈ Ioc z M, (M:ℝ) * ((p:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p _
      rw [show (A p).card = M/(p^2) from Nat.card_multiples' M (p^2)]
      calc
        _ ≤ (M:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by rw [Nat.cast_pow,div_eq_mul_inv]
    _ = (M:ℝ) * ∑ p ∈ Ioc z M, ((p:ℝ)^2)⁻¹ := (mul_sum (Ioc z M) _ (M:ℝ)).symm
    _ ≤ (M:ℝ) * ((z:ℝ)⁻¹-(M:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hz.ne' hzM) (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

def chenWeight (N k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Chen k then 1 else 0

def switchedWeight (N z y k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ k.Prime then signedWeight z y (k+2) else 0

private theorem masked_weight_le (N z y d k : ℕ) (hsize : N+2 ≤ z*y^3) :
    restrictCubes d (switchedWeight N z y) k ≤ restrictCubes d (chenWeight N) k +
      (if k ≤ N ∧ squareHit z (k+2) then 1 else 0) := by
  have h₀ : 0 ≤ (if k ≤ N ∧ squareHit z (k+2) then 1 else 0 : ℝ) := by split <;> norm_num
  by_cases hc : Cube d k
  · simp only [restrictCubes, ite_eq_left hc, switchedWeight, chenWeight]
    by_cases hk : N/2 < k ∧ k ≤ N ∧ k.Prime
    · rw [ite_eq_left hk]
      simpa [Chen,hk.1,hk.2.1,hk.2.2] using
        (signed_le_indicator (z:=z) (y:=y) (k:=k+2) (by omega) (by omega))
    · rw [ite_eq_right hk]
      split <;> linarith
  · simpa only [restrictCubes,ite_eq_right hc,zero_add] using h₀

/-- The signed sieve can replace the Chen indicator in convolution with any bounded
nonnegative test, at the cost of the explicitly counted square divisors. -/
theorem switched_convolution {N z y : ℕ} (hz : 0 < z) (hzM : z ≤ N+2)
    (hsize : N+2 ≤ z*y^3) (d n : ℕ) (h : ℕ → ℝ) (H : ℝ)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ H) :
    convolution (restrictCubes d (switchedWeight N z y)) h n ≤
      convolution (restrictCubes d (chenWeight N)) h n + (((N+2 : ℕ):ℝ) / z)*H := by
  let S := (range n.succ).filter fun k => k ≤ N ∧ squareHit z (k+2)
  have hS : (S.card:ℝ) ≤ ((N+2 : ℕ):ℝ)/z := by
    apply le_trans _ (squareHit_card hz hzM)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun k => k+2)
    · intro k hk
      obtain ⟨_,hkN,hk'⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (show k+2 < (N+2).succ by omega),
        (by omega : k+2 ≠ 0),hk'⟩
    · intro i _ j _ h; exact Nat.add_right_cancel h
  have herr : (∑ k ∈ range n.succ, if k ≤ N ∧ squareHit z (k+2) then H else 0) =
      (S.card:ℝ)*H := by rw [← sum_filter]; simp [S]
  simp only [convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ k ∈ range n.succ, (restrictCubes d (chenWeight N) k * h (n-k) +
        (if k ≤ N ∧ squareHit z (k+2) then H else 0)) := by
      apply sum_le_sum
      intro k _
      have hm := mul_le_mul_of_nonneg_right (masked_weight_le N z y d k hsize) (hh (n-k)).1
      split_ifs at hm ⊢ <;> linarith only [hm,(hh (n-k)).2]
    _ ≤ _ := by
      rw [sum_add_distrib,herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hS ((hh 0).1.trans (hh 0).2))

/-- At the one-tenth and eight-twenty-fifths cutoffs the large-square correction
has a power saving, uniformly in the target, cube restriction and test function. -/
theorem switched_convolution_power :
    ∀ᶠ N : ℕ in Filter.atTop,
      let M := N+2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      ∀ (d n : ℕ) (h : ℕ → ℝ) (H : ℝ), (∀ k, 0 ≤ h k ∧ h k ≤ H) →
        convolution (restrictCubes d (switchedWeight N z y)) h n ≤
        convolution (restrictCubes d (chenWeight N)) h n + 2*(M:ℝ)^(9/10:ℝ)*H := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<3/50)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16)
  filter_upwards [Filter.eventually_ge_atTop T] with N hNT
  dsimp only
  let M := N+2
  let z := FareyBrun.cut M 10
  let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  have hMpos : (0:ℝ) < M := by linarith
  have h₀ : 16 ≤ (M:ℝ)^(3/50:ℝ) := hT M (by dsimp [M]; omega)
  have h₁ : 2 ≤ (M:ℝ)^(1/10:ℝ) := (by norm_num : (2:ℝ) ≤ 16).trans
    (h₀.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)))
  have h₂ : 2 ≤ (M:ℝ)^(8/25:ℝ) :=
    h₁.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hfloor {x : ℝ} (hx : 2 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hz : (M:ℝ)^(1/10:ℝ) ≤ 2*(z:ℝ) := hfloor h₁
  have hy : (M:ℝ)^(8/25:ℝ) ≤ 2*(y:ℝ) := hfloor h₂
  have hzn : 0 < z := by
    have hpos : 0 < (z:ℝ) := by linarith
    exact_mod_cast hpos
  have hzM := (FareyBrun.cut_le_sqrt M 10 (by dsimp [M]; omega) (by decide)).trans (Nat.sqrt_le_self _)
  have hsize : M ≤ z*y^3 := by
    have h := mul_le_mul hz (pow_le_pow_left₀ (by positivity) hy 3) (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast hMpos.le, ← Real.rpow_add hMpos,
      show (1/10:ℝ)+8/25*(3:ℕ) = 1+3/50 by norm_num, Real.rpow_add hMpos, Real.rpow_one] at h
    exact_mod_cast (by nlinarith only [h,mul_le_mul_of_nonneg_left h₀ hMpos.le] :
      (M:ℝ) ≤ (z:ℝ)*(y:ℝ)^3)
  have htail : (M:ℝ)/z ≤ 2*(M:ℝ)^(9/10:ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hzn : (0:ℝ) < z)]
    have h := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ (M:ℝ)^(9/10:ℝ))
    rw [← Real.rpow_add hMpos, show (9/10:ℝ)+1/10=1 by norm_num, Real.rpow_one] at h
    linarith
  intro d n h H hh
  exact (switched_convolution hzn hzM hsize d n h H hh).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail ((hh 0).1.trans (hh 0).2)))

end ChenSieve

namespace PrimeFourier

open Finset OAI.Problem337.VaughanBilinear

def logPrime (k : ℕ) : ℂ := if k.Prime then (Real.log (k:ℝ) : ℂ) else 0

def exponentialSum (N : ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), f k * phase ((k:ℝ)*t)

def minorFrequency (N : ℕ) (x : ℝ) : Prop :=
  let Q := ⌊(N:ℝ)^(1/3:ℝ)⌋₊
  let H : ℕ := 256*Q*(Nat.log 2 (N+2))^2
  ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
     |Int.fract x - (a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*N)

private theorem periodic_prime_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ x : ℝ, minorFrequency N x →
      ‖exponentialSum N logPrime x‖ ≤ (N:ℝ)^(5/6+ε) := by
  obtain ⟨T,hT⟩ := Conjectures.Goldbach.UnconditionalMinorFiveSixths ε hε
  refine ⟨T,?_⟩
  intro N hN x hx
  have h := hT N hN (Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ hx
  apply le_trans (le_of_eq (congrArg norm ?_)) h
  apply sum_congr rfl
  intro k _
  have he : phase ((k:ℝ)*x) = phase ((k:ℝ)*Int.fract x) := by
    rw [mul_comm (k:ℝ),mul_comm (k:ℝ),phase_nat_mul,phase_nat_mul,phase_fract]
  rw [he]
  by_cases hp : k.Prime <;> simp [logPrime,hp,phase,Real.fourierChar_apply]

private theorem character_phase {d : ℕ} [NeZero d] (k : ℕ) (j : ZMod d) :
    ZMod.stdAddChar ((k:ZMod d)*j) = phase ((k:ℝ)*j.val/d) := by
  have he : (k:ZMod d)*j = ((k*j.val:ℕ):ℤ) := by simp
  rw [he,ZMod.stdAddChar_coe,phase_eq_geometric_phase]
  congr 1
  push_cast
  ring

private theorem residue_sum (N d : ℕ) [NeZero d] (f : ℕ → ℂ) (t : ℝ) :
    (∑ k ∈ range (N+1), if d ∣ k+2 then f k*phase ((k:ℝ)*t) else 0) =
    (d:ℂ)⁻¹ * ∑ j : ZMod d, phase (2*(j.val:ℝ)/d) * exponentialSum N f (t+j.val/d) := by
  have orth (k : ℕ) : (∑ j : ZMod d, ZMod.stdAddChar ((k:ZMod d)*j)) =
      if d ∣ k then (d:ℂ) else 0 := by
    by_cases hd : d ∣ k
    · simp [(ZMod.natCast_eq_zero_iff k d).mpr hd,hd,ZMod.card]
    · rw [ite_eq_right hd]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d
        ((not_congr (ZMod.natCast_eq_zero_iff k d)).mpr hd))
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  calc
    _ = ∑ k ∈ range (N+1), (d:ℂ)⁻¹ * (∑ j : ZMod d, ZMod.stdAddChar (((k+2:ℕ):ZMod d)*j)) *
          (f k*phase ((k:ℝ)*t)) := by
      apply sum_congr rfl
      intro k _
      rw [orth]
      split_ifs <;> simp [hn]
    _ = _ := by
      simp only [exponentialSum,mul_sum,sum_mul,character_phase]
      simp only [Nat.cast_add,Nat.cast_ofNat]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      have he : phase (((k:ℝ)+2)*j.val/d) * phase ((k:ℝ)*t) =
          phase (2*(j.val:ℝ)/d)*phase ((k:ℝ)*(t+j.val/d)) := by
        simp only [phase,← Circle.coe_mul,← AddChar.map_add_eq_mul]
        congr 2
        ring
      linear_combination (d:ℂ)⁻¹ * f k * he

private theorem residue_bound {N d : ℕ} [NeZero d] {t B : ℝ} (f : ℕ → ℂ)
    (hB : ∀ j : ZMod d, ‖exponentialSum N f (t+j.val/d)‖ ≤ B) :
    ‖∑ k ∈ range (N+1), if d ∣ k+2 then f k*phase ((k:ℝ)*t) else 0‖ ≤ B := by
  rw [residue_sum,norm_mul,norm_inv,Complex.norm_natCast]
  have hsum : ‖∑ j : ZMod d, phase (2*(j.val:ℝ)/d)*exponentialSum N f (t+j.val/d)‖ ≤ (d:ℝ)*B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j : ZMod d, B := sum_le_sum fun j _ => by simpa [norm_mul] using hB j
      _ = _ := by simp [ZMod.card]
  have hpos : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

def divisorWeight (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ d ∈ S, if d ∣ k then w d else 0

/-- Fourier cancellation for genuine logarithmically weighted primes with shifted
divisor weights, away from the rational translates of the major arcs. -/
theorem shifted_prime_minor_arcs :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S →
      (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) → ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) →
      ∀ t : ℝ, (∀ d ∈ S, ∀ j : ZMod d, minorFrequency N (t+j.val/d)) →
      ‖exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t‖ ≤ (N:ℝ)^(11/12:ℝ) := by
  obtain ⟨T,hT⟩ := periodic_prime_bound (by norm_num : (0:ℝ)<1/24)
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw t ht
  let F := fun d : ℕ => ∑ k ∈ range (N+1), if d ∣ k+2 then logPrime k * phase ((k:ℝ)*t) else 0
  have heq : exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t =
      ∑ d ∈ S, w d * F d := by
    simp only [exponentialSum,divisorWeight,F,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [heq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _d ∈ S, (N:ℝ)^(5/6+1/24:ℝ) := by
      apply sum_le_sum
      intro d hd
      let : NeZero d := ⟨fun h => hs (h ▸ hd)⟩
      have hf : ‖F d‖ ≤ (N:ℝ)^(5/6+1/24:ℝ) := residue_bound logPrime
        (fun j => hT N (by omega) _ (ht d hd j))
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hw d hd) hf (norm_nonneg _) zero_le_one
    _ = (S.card:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) := by simp
    _ ≤ (N:ℝ)^(1/24:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0:ℝ)<N)]
      norm_num

private def transform {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (b : ZMod m) : ℂ :=
  ∑ k : ZMod m, h k * ZMod.stdAddChar (b*k)

/-- The indicated frequencies in the finite Fourier expansion of the convolution. -/
def band {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  (m:ℂ)⁻¹ * transform (fun b => if b ∈ A then F b * transform h b else 0) (-a)

private theorem inversion {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (a : ZMod m) :
    (m:ℂ)⁻¹ * transform (transform h) (-a) = h a := by
  have orth (u : ZMod m) : ∑ b : ZMod m, ZMod.stdAddChar (u*b) = if u=0 then (m:ℂ) else 0 := by
    split_ifs with hu
    · simp [hu,ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hu)
  have he : transform (transform h) (-a) = ∑ k : ZMod m, h k * ∑ b : ZMod m,
      ZMod.stdAddChar ((k-a)*b) := by
    simp only [transform,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro b _
    rw [mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [he]
  simp only [orth,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem band_partition {m : ℕ} [NeZero m] (N : ℕ) (f : ℕ → ℂ) (h : ZMod m → ℂ)
    (A : Finset (ZMod m)) (a : ZMod m) :
    let F := fun b : ZMod m => exponentialSum N f (b.val/m)
    band A F h a + band Aᶜ F h a = ∑ k ∈ range (N+1), f k * h (a-k) := by
  dsimp only
  let χ : AddChar (ZMod m) ℂ := ZMod.stdAddChar
  have he (k : ℕ) (b : ZMod m) : phase ((k:ℝ)*(b.val/m)) * χ ((-a)*b) = χ ((-(a-k))*b) := by
    rw [← mul_div_assoc,← character_phase,← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (m:ℂ)⁻¹ * ∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b) := by
      unfold band
      rw [← mul_add]
      congr 1
      change (∑ b : ZMod m, _) + (∑ b : ZMod m, _) = _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb,χ]
    _ = ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * transform (transform h) (-(a-k))) := by
      change (m:ℂ)⁻¹ * (∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b)) =
        ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * (∑ b : ZMod m, transform h b * χ ((-(a-k))*b)))
      simp only [exponentialSum,sum_mul,mul_sum]
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro b _
      linear_combination (m:ℂ)⁻¹ * f k * transform h b * (he k b)
    _ = _ := by simp only [inversion]

theorem band_energy {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ)
    {B : ℝ} (hF : ∀ b ∈ A, ‖F b‖ ≤ B) :
    ∑ a : ZMod m, ‖band A F h a‖^2 ≤ B^2 * ∑ k : ZMod m, ‖h k‖^2 := by
  let g := fun b : ZMod m => if b ∈ A then F b * transform h b else 0
  have parse (v : ZMod m → ℂ) : ∑ a : ZMod m, ‖transform v a‖^2 =
      (m:ℝ)*∑ k : ZMod m, ‖v k‖^2 := B13BoundedStepProductSavingProof.cyclic_weighted_parseval v
  have hneg : ∑ a : ZMod m, ‖transform g (-a)‖^2 = ∑ a : ZMod m, ‖transform g a‖^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hh : (∑ b : ZMod m, ‖g b‖^2) ≤ B^2 * ∑ b : ZMod m, ‖transform h b‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    by_cases hb : b ∈ A
    · simpa only [g,ite_eq_left hb,norm_mul,mul_pow] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF b hb) 2) (sq_nonneg ‖transform h b‖)
    · simp only [g,ite_eq_right hb,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
  rw [parse h] at hh
  have hpos : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  change (∑ a : ZMod m, ‖(m:ℂ)⁻¹ * transform g (-a)‖^2) ≤ _
  simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← mul_sum,hneg,parse g]
  calc
    _ = (m:ℝ)⁻¹ * ∑ k : ZMod m, ‖g k‖^2 := by field_simp
    _ ≤ (m:ℝ)⁻¹ * (B^2 * ((m:ℝ)*∑ k : ZMod m, ‖h k‖^2)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
    _ = _ := by field_simp

def minorBand (m N : ℕ) [NeZero m] (S : Finset ℕ) : Finset (ZMod m) :=
  univ.filter fun b => ∀ d ∈ S, ∀ j : ZMod d, minorFrequency N ((b.val:ℝ)/m+j.val/d)

/-- On the minor frequencies the exceptional targets of the actual shifted-prime
convolution have a power saving for every test of bounded quadratic mass. -/
theorem minor_convolution_exceptions :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S → (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) →
      ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) → ∀ (m : ℕ) [NeZero m],
      ∀ h : ZMod m → ℂ, (∑ k : ZMod m, ‖h k‖^2) ≤ N → ∀ η : ℝ, 0 < η →
      let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
      (((univ : Finset (ZMod m)).filter fun a => η*N < ‖band (minorBand m N S) F h a‖).card:ℝ) ≤
        (N:ℝ)^(5/6:ℝ)/η^2 := by
  obtain ⟨T,hT⟩ := shifted_prime_minor_arcs
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw m _ h hh η hη
  dsimp only
  let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
  let A := minorBand m N S
  let E := (univ : Finset (ZMod m)).filter fun a => η*N < ‖band A F h a‖
  have hpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  have hmass := (band_energy A F h (fun b hb => hT N (by omega) S hs hlen w hw _
    (mem_filter.mp hb).2)).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hbad : (E.card:ℝ)*(η*N)^2 ≤ ∑ a : ZMod m, ‖band A F h a‖^2 := by
    calc
      _ = ∑ _a ∈ E, (η*N)^2 := by simp
      _ ≤ ∑ a ∈ E, ‖band A F h a‖^2 := sum_le_sum (fun a ha => pow_le_pow_left₀
        (mul_nonneg hη.le hpos.le) (mem_filter.mp ha).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sq_nonneg _)
  have hpow : ((N:ℝ)^(11/12:ℝ))^2*N = (N:ℝ)^(5/6:ℝ)*(N:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add_one hpos.ne',
      ← Real.rpow_add_natCast hpos.ne']
    norm_num
  rw [hpow] at hmass
  change (E.card:ℝ) ≤ _
  apply (le_div_iff₀ (pow_pos hη 2)).mpr
  by_contra! hlarge
  have hlt := mul_lt_mul_of_pos_right hlarge (pow_pos hpos 2)
  nlinarith only [hbad.trans hmass,hlt]

end PrimeFourier

open scoped BigOperators ComplexConjugate
namespace SwitchedArcs
open Finset OAI.Problem337

def largerFactor (n : ℕ) : ℕ := n / n.minFac

def primePair (lo hi y n : ℕ) : Prop :=
  n.minFac.Prime ∧ (largerFactor n).Prime ∧ lo < n.minFac ∧ n.minFac ≤ hi ∧
    n.minFac ≤ largerFactor n ∧ y < largerFactor n

private theorem recover_pair (n : ℕ) : n.minFac * largerFactor n = n :=
  Nat.mul_div_cancel' (Nat.minFac_dvd n)

private theorem pair_min {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a*b).minFac = a := by
  have hprod : 1 < a*b := by nlinarith [ha.two_le,hb.two_le]
  have h := Nat.minFac_prime (by omega : a*b ≠ 1)
  have hle := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
  rcases h.dvd_mul.mp (Nat.minFac_dvd _) with h₁ | h₂
  · exact (Nat.prime_dvd_prime_iff_eq h ha).mp h₁
  · have he := (Nat.prime_dvd_prime_iff_eq h hb).mp h₂
    omega

private theorem triple_min {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) : (a*b*c).minFac = a := by
  have hprod : 1 < a*b*c := by nlinarith [ha.two_le,hb.two_le,hc.two_le,Nat.mul_le_mul ha.two_le hb.two_le]
  have h := Nat.minFac_prime (by omega : a*b*c ≠ 1)
  have hle := Nat.minFac_le_of_dvd ha.two_le ((dvd_mul_right a b).trans (dvd_mul_right (a*b) c))
  rcases h.dvd_mul.mp (Nat.minFac_dvd _) with h₁ | h₂
  · rcases h.dvd_mul.mp h₁ with hx | hx
    · exact (Nat.prime_dvd_prime_iff_eq h ha).mp hx
    · have he := (Nat.prime_dvd_prime_iff_eq h hb).mp hx
      omega
  · have he := (Nat.prime_dvd_prime_iff_eq h hc).mp h₂
    omega

def tripleRows (X lo hi y L U V W : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc L U) ×ˢ ((Icc V W).filter (primePair lo hi y))).filter fun e =>
    e.1.Prime ∧ largerFactor e.2 ≤ e.1 ∧ e.1 * e.2 ≤ X

def tripleValues (X lo hi y L U V W : ℕ) : Finset ℕ :=
  (tripleRows X lo hi y L U V W).image fun e => e.1 * e.2

theorem largest_factor_of_row {lo hi y m c : ℕ} (hm : primePair lo hi y m)
    (hc : c.Prime) (hbc : largerFactor m ≤ c) :
    largerFactor (largerFactor (c*m)) = c := by
  obtain ⟨ha,hb,_,_,hab,_⟩ := hm
  have he : c*m = m.minFac * largerFactor m * c := by rw [recover_pair,mul_comm]
  have h₁ := triple_min ha hb hc hab hbc
  have h₂ := pair_min hb hc hbc
  unfold largerFactor
  rw [he,h₁,mul_assoc,Nat.mul_div_cancel_left _ (Nat.minFac_pos _),h₂,Nat.mul_div_cancel_left _ hb.pos]

theorem tripleRows_prod_injective (X lo hi y L U V W : ℕ) :
    Set.InjOn (fun e : ℕ × ℕ => e.1*e.2) (tripleRows X lo hi y L U V W) := by
  rintro ⟨c,m⟩ hx ⟨d,n⟩ hy he
  obtain ⟨hm,hc,hbc,_⟩ := mem_filter.mp hx
  obtain ⟨hn,hd,hbd,_⟩ := mem_filter.mp hy
  have hm' := (mem_filter.mp (mem_product.mp hm).2).2
  have hn' := (mem_filter.mp (mem_product.mp hn).2).2
  change c*m=d*n at he
  have hl := congrArg (fun k => largerFactor (largerFactor k)) he
  rw [largest_factor_of_row hm' hc hbc,largest_factor_of_row hn' hd hbd] at hl
  change c=d at hl
  subst d
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hc.pos he)

/-- Every switched integer occurs once, including repeated prime factors. -/
theorem full_triple_values (X lo hi y : ℕ) :
    tripleValues X lo hi y 1 X 1 X = (Icc 1 X).filter (ChenSieve.triple lo hi y) := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨c,m⟩,he,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp he
    obtain ⟨hl,hm⟩ := mem_product.mp h
    obtain ⟨ha,hb,hlo,hhi,hab,hy⟩ := (mem_filter.mp hm).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hc.pos (mem_Icc.mp (mem_filter.mp hm).1).1,hsize⟩,
      m.minFac,largerFactor m,c,ha,hb,hc,hlo,hhi,hab,hy,hbc,?_⟩
    rw [recover_pair,mul_comm]
  · intro hk
    obtain ⟨hk,a,b,c,ha,hb,hc,hlo,hhi,hab,hy,hbc,rfl⟩ := mem_filter.mp hk
    have hsize := (mem_Icc.mp hk).2
    have hm := pair_min ha hb hab
    have hb' : largerFactor (a*b) = b := by rw [largerFactor,hm,Nat.mul_div_cancel_left _ ha.pos]
    have hp := Nat.mul_pos ha.pos hb.pos
    have hcX := (Nat.le_mul_of_pos_left c hp).trans hsize
    have hmX := (Nat.le_mul_of_pos_right (a*b) hc.pos).trans hsize
    refine mem_image.mpr ⟨⟨c,a*b⟩,mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hc.pos,hcX⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hmX⟩,?_⟩⟩,hc,by simpa only [hb'] using hbc,?_⟩,?_⟩
    · simpa only [primePair,hm,hb'] using And.intro ha ⟨hb,hlo,hhi,hab,hy⟩
    · simpa only [mul_comm c] using hsize
    · exact mul_comm _ _

private def clippedColumn (θ : ℝ) (l u : ℕ → ℕ) (c n : ℕ) : ℂ :=
  if l n ≤ c ∧ c ≤ u n then HyperbolaCorrelation.phase (θ*c*n) else 0

private theorem clipped_correlation (θ : ℝ) (l u : ℕ → ℕ) (L U n k : ℕ) :
    ‖∑ c ∈ Icc L U, clippedColumn θ l u c n * conj (clippedColumn θ l u c k)‖ ≤
      VaughanBilinear.geometricBound (U+1-L) (θ*((n:ℝ)-k)) := by
  let I := max L (max (l n) (l k))
  let J := min U (min (u n) (u k))
  have hs : (Icc L U).filter (fun c => (l n ≤ c ∧ c ≤ u n) ∧ (l k ≤ c ∧ c ≤ u k)) = Icc I J := by
    ext c
    simp only [I,J,mem_filter,mem_Icc,max_le_iff,le_min_iff]
    tauto
  have he : (∑ c ∈ Icc L U, clippedColumn θ l u c n * conj (clippedColumn θ l u c k)) =
      ∑ c ∈ Icc I J, HyperbolaCorrelation.phase ((θ*((n:ℝ)-k))*c) := by
    rw [←hs,sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hn : l n ≤ c ∧ c ≤ u n <;> by_cases hk : l k ≤ c ∧ c ≤ u k <;>
      simp only [clippedColumn,hn,hk,and_self,ite_true,ite_false,false_and,and_false,
        map_zero,mul_zero,zero_mul,←HyperbolaCorrelation.phase_sub]
    congr 1
    ring
  rw [he]
  apply (HyperbolaCorrelation.phase_sum_Icc_le _ I J).trans
  apply HyperbolaCorrelation.geometricBound_mono
  dsimp [I,J]
  omega

private theorem clipped_minor_energy (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (l u : ℕ → ℕ) (L U V K : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico V (V+K))
    (f g : ℕ → ℂ) :
    ‖∑ c ∈ Icc L U, f c * ∑ n ∈ s, g n * clippedColumn θ l u c n‖^2 ≤
      (∑ c ∈ Icc L U, ‖f c‖^2) *
      ((2*(K:ℝ)/q+1)*(2*((U+1-L:ℕ):ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) *
      ∑ n ∈ s, ‖g n‖^2 := by
  apply VaughanBilinear.norm_bilinear_sq_le_energy
  intro n _
  apply (sum_le_sum (fun k _ => clipped_correlation θ l u L U n k)).trans
  simpa only [Int.cast_sub,Int.cast_natCast] using
    VaughanBilinear.sum_geometricBound_difference_le θ a q hq hcop happrox (U+1-L) s
      (fun k : ℕ => (k:ℤ)) V K (fun k hk => by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hs hk)
        exact mem_Ico.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩)
      (fun i _ j _ he => by change (i:ℤ)=(j:ℤ) at he; exact_mod_cast he) (n:ℤ)

/-- Fourier energy of the actual ordered triple products in a block. -/
theorem triple_minor_energy (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y L U V W : ℕ) :
    let M := ((U+1-L:ℕ):ℝ)
    let K := ((W+1-V:ℕ):ℝ)
    ‖∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      M * ((2*K/q+1)*(2*M+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) * K := by
  dsimp only
  let s := (Icc V W).filter (primePair lo hi y)
  let f := fun c : ℕ => if c.Prime then (1:ℂ) else 0
  have he : (∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)) =
      ∑ c ∈ Icc L U, f c * ∑ n ∈ s, (1:ℂ)*clippedColumn θ largerFactor (fun n => X/n) c n := by
    rw [tripleValues,sum_image (tripleRows_prod_injective ..),tripleRows,sum_filter,sum_product]
    apply sum_congr rfl
    intro c _
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hpair := (mem_filter.mp hn).2
    have hnpos : 0<n := by
      rcases hpair with ⟨ha,hb,_⟩
      rw [←recover_pair n]
      exact Nat.mul_pos ha.pos hb.pos
    dsimp only
    simp only [clippedColumn,←Nat.le_div_iff_mul_le hnpos]
    by_cases hc : c.Prime <;> by_cases hb : largerFactor n ≤ c ∧ c ≤ X/n <;>
      simp only [f,hc,hb,true_and,false_and,ite_true,ite_false,zero_mul,one_mul,Nat.cast_mul,mul_assoc]
  have hs : s ⊆ Ico V (V+(W+1-V)) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨h₁,by omega⟩
  have hf : (∑ c ∈ Icc L U, ‖f c‖^2) ≤ ((U+1-L:ℕ):ℝ) := by
    calc
      _ ≤ ∑ _c ∈ Icc L U, (1:ℝ) := sum_le_sum (fun c _ => by by_cases hp : c.Prime <;> simp [f,hp])
      _ = _ := by simp [Nat.card_Icc]
  have hg : (∑ _n ∈ s, ‖(1:ℂ)‖^2) ≤ ((W+1-V:ℕ):ℝ) := by
    simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.card_Icc V W)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  rw [he]
  apply (clipped_minor_energy θ a q hq hcop happrox largerFactor (fun n => X/n) L U V _ s hs f (fun _ => 1)).trans
  gcongr

/-- Uniform over approximants between the two major-arc cutoffs. -/
theorem triple_minor_saving (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y L U V W : ℕ) (Y : ℝ) (hY : 0 < Y) (hleft : Y ≤ q)
    (hright : (q:ℝ) ≤ X/Y)
    (hM : ((U+1-L:ℕ):ℝ) ≤ X/Y) (hK : ((W+1-V:ℕ):ℝ) ≤ X/Y)
    (hMK : ((U+1-L:ℕ):ℝ)*((W+1-V:ℕ):ℝ) ≤ 4*X) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  let M := ((U+1-L:ℕ):ℝ)
  let K := ((W+1-V:ℕ):ℝ)
  let H := 1+Real.log (2*(q:ℝ))
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ (X:ℝ)/Y := by positivity
  have hBH := le_mul_of_one_le_right hB hH
  have h₁ : M*K/q ≤ 4*((X:ℝ)/Y) := by
    rw [←mul_div_assoc]
    exact (div_le_div_of_nonneg_right hMK (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hY hleft)
  have hsc : (2*K/q+1)*(2*M+4*(q:ℝ)*H) ≤ 30*((X:ℝ)/Y*H) := by
    calc
      _ = 4*(M*K/q)+8*(K*H)+2*M+4*((q:ℝ)*H) := by field_simp; ring
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ H)
        have hqb := mul_le_mul_of_nonneg_right hright (by linarith : 0 ≤ H)
        change K*H ≤ _ at hk
        change M ≤ _ at hM
        linarith
  apply (triple_minor_energy θ a q hq hcop happrox X lo hi y L U V W).trans
  change M*((2*K/q+1)*(2*M+4*(q:ℝ)*H))*K ≤ _
  calc
    _ = (M*K)*((2*K/q+1)*(2*M+4*(q:ℝ)*H)) := by ring
    _ ≤ (4*(X:ℝ))*(30*((X:ℝ)/Y*H)) :=
      mul_le_mul hMK hsc (by dsimp [M,K]; positivity) (by positivity)
    _ = _ := by dsimp [H]; ring

private def shellTop (X lo j : ℕ) := min (2^(j+1)-1) (X/(lo+1))
private def pairTop (X lo j : ℕ) := min (X/2^j) (X/(lo+1))
private def lastShell (k : ℕ) := Nat.log 2 (largerFactor (largerFactor k))

private theorem shell_filter (X lo hi y j : ℕ) :
    (tripleValues X lo hi y 1 X 1 X).filter (fun k => lastShell k = j) =
      tripleValues X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hv,hj⟩ := mem_filter.mp hk
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hv
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    obtain ⟨hmx,hp⟩ := mem_filter.mp hm
    change c*m ≤ X at hsize
    change primePair lo hi y m at hp
    change largerFactor m ≤ c at hbc
    change Nat.log 2 (largerFactor (largerFactor (c*m))) = j at hj
    rw [largest_factor_of_row hp hc hbc] at hj
    obtain ⟨hpow,hpow'⟩ := (Nat.log_eq_iff (Or.inr ⟨by decide,hc.ne_zero⟩)).mp hj
    obtain ⟨ha,hb,hlo,_,hab,_⟩ := hp
    have hmle : lo+1 ≤ m := calc
      lo+1 ≤ m.minFac := hlo
      _ ≤ m.minFac*largerFactor m := Nat.le_mul_of_pos_right _ hb.pos
      _ = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hcle : lo+1 ≤ c := by omega
    have hcH := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mpr ((Nat.mul_le_mul_left c hmle).trans hsize)
    have hmH := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mpr
      ((Nat.mul_le_mul_left m hcle).trans ((mul_comm c m) ▸ hsize))
    have hmJ := (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
      ((Nat.mul_le_mul_left m hpow).trans ((mul_comm c m) ▸ hsize))
    exact mem_image.mpr ⟨⟨c,m⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hpow,le_min (by omega) hcH⟩,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmx).1,le_min hmJ hmH⟩,(mem_filter.mp hm).2⟩⟩,hc,hbc,hsize⟩,rfl⟩
  · intro hk
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    obtain ⟨hmx,hp⟩ := mem_filter.mp hm
    obtain ⟨hcl,hcu⟩ := mem_Icc.mp hcx
    obtain ⟨hml,hmu⟩ := mem_Icc.mp hmx
    change c ≤ min (2^(j+1)-1) (X/(lo+1)) at hcu
    change m ≤ min (X/2^j) (X/(lo+1)) at hmu
    obtain ⟨hcut,hcH⟩ := le_min_iff.mp hcu
    have hcx := hcH.trans (Nat.div_le_self ..)
    have hmx := ((le_min_iff.mp hmu).2).trans (Nat.div_le_self ..)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨⟨c,m⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hc.pos,hcx⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hml,hmx⟩,hp⟩⟩,hc,hbc,hsize⟩,rfl⟩,?_⟩
    change Nat.log 2 (largerFactor (largerFactor (c*m))) = j
    rw [largest_factor_of_row hp hc hbc]
    have hpow : 0 < 2^(j+1) := by positivity
    exact (Nat.log_eq_iff (Or.inr ⟨by decide,hc.ne_zero⟩)).mpr ⟨hcl,by change c < 2^(j+1); omega⟩

private theorem shell_dimensions (X lo j : ℕ) (Y : ℝ) (hY : 0 < Y) (hlo : Y ≤ (lo+1:ℕ)) :
    ((shellTop X lo j+1-2^j:ℕ):ℝ) ≤ X/Y ∧ ((pairTop X lo j:ℕ):ℝ) ≤ X/Y ∧
    ((shellTop X lo j+1-2^j:ℕ):ℝ)*((pairTop X lo j:ℕ):ℝ) ≤ 4*X := by
  have hH : ((X/(lo+1):ℕ):ℝ) ≤ X/Y :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hY hlo)
  have hpos : 0<2^j := by positivity
  have h₁ : shellTop X lo j ≤ X/(lo+1) := min_le_right ..
  have h₂ : shellTop X lo j ≤ 2^(j+1)-1 := min_le_left ..
  have h₃ : pairTop X lo j ≤ X/(lo+1) := min_le_right ..
  have h₄ : pairTop X lo j ≤ X/2^j := min_le_left ..
  have hs : shellTop X lo j+1-2^j ≤ 2^j := by rw [pow_succ] at h₂; omega
  have hm := Nat.mul_le_mul hs h₄
  have hm' : (shellTop X lo j+1-2^j)*pairTop X lo j ≤ X :=
    hm.trans (Nat.mul_div_le X (2^j))
  refine ⟨le_trans ?_ hH,le_trans ?_ hH,?_⟩
  · exact_mod_cast (show shellTop X lo j+1-2^j ≤ X/(lo+1) by omega)
  · exact_mod_cast h₃
  · exact_mod_cast (by omega : (shellTop X lo j+1-2^j)*pairTop X lo j ≤ 4*X)

/-- Dyadic decomposition of the complete switched weight for an arbitrary test. -/
theorem triple_shell_sum (X lo hi y : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), f k) =
      ∑ i ∈ range (Nat.log 2 X+1), ∑ k ∈ tripleValues X lo hi y (2^i)
        (min (2^(i+1)-1) (X/(lo+1))) 1 (min (X/2^i) (X/(lo+1))), f k := by
  let A := tripleValues X lo hi y 1 X 1 X
  have hbin (k : ℕ) (hk : k ∈ A) : lastShell k ∈ range (Nat.log 2 X+1) := by
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,_⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    apply mem_range.mpr
    change Nat.log 2 (largerFactor (largerFactor (c*m))) < Nat.log 2 X+1
    rw [largest_factor_of_row (mem_filter.mp hm).2 hc hbc]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hcx).2)
  rw [←full_triple_values,←sum_fiberwise_of_maps_to hbin f]
  apply sum_congr rfl
  intro i _
  rw [show A.filter (fun k => lastShell k=i)=_ from shell_filter X lo hi y i]
  rfl

/-- The complete switched triple, summed over all factor sizes with their original ordering. -/
theorem full_triple_minor (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y : ℕ) (Y : ℝ) (hY : 0 < Y) (hlo : Y ≤ (lo+1:ℕ))
    (hleft : Y ≤ q) (hright : (q:ℝ) ≤ X/Y) :
    ‖∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      ((Nat.log 2 X+1:ℕ):ℝ)^2*(120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y) := by
  let J := range (Nat.log 2 X+1)
  let F := fun j : ℕ => ∑ k ∈ tripleValues X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j),
    HyperbolaCorrelation.phase (θ*k)
  let B := 120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by
    have h : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hblock (j : ℕ) : ‖F j‖ ≤ Real.sqrt B := by
    apply (Real.le_sqrt (norm_nonneg _) hB).mpr
    dsimp only [F]
    obtain ⟨hm,hk,hmk⟩ := shell_dimensions X lo j Y hY hlo
    simpa only [Nat.add_sub_cancel] using
      triple_minor_saving θ a q hq hcop happrox X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j)
        Y hY hleft hright hm (by simpa using hk) (by simpa using hmk)
  rw [triple_shell_sum]
  change ‖∑ j ∈ J, F j‖^2 ≤ _
  have hnorm : ‖∑ j ∈ J, F j‖ ≤ ((Nat.log 2 X+1:ℕ):ℝ)*Real.sqrt B := calc
    _ ≤ ∑ j ∈ J, ‖F j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ J, Real.sqrt B := sum_le_sum (fun j _ => hblock j)
    _ = _ := by simp [J]
  simpa only [mul_pow,Real.sq_sqrt hB,B] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

def approxMinorBand (m X : ℕ) [NeZero m] (Y : ℝ) : Finset (ZMod m) :=
  univ.filter fun b => ∃ (a : ℤ) (q : ℕ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
    |(b.val:ℝ)/m-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ Y ≤ q ∧ (q:ℝ) ≤ X/Y

/-- The exceptional set for the complete triple-product convolution on the
minor bands, for every test of bounded quadratic mass. -/
theorem triple_minor_convolution (X lo hi y m : ℕ) [NeZero m] (hX : 0 < X)
    (Y : ℝ) (hY : 1 ≤ Y) (hlo : Y ≤ (lo+1:ℕ)) (h : ZMod m → ℂ)
    (hmass : (∑ k : ZMod m, ‖h k‖^2) ≤ X) (η : ℝ) (hη : 0 < η) :
    let F := fun b : ZMod m => ∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y),
      HyperbolaCorrelation.phase (((b.val:ℝ)/m)*k)
    (((univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band (approxMinorBand m X Y) F h n‖)).card:ℝ) ≤
      ((Nat.log 2 X+1:ℕ):ℝ)^2*120*(1+Real.log (2*(X:ℝ)))*X/(Y*η^2) := by
  let F := fun b : ZMod m => ∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y),
    HyperbolaCorrelation.phase (((b.val:ℝ)/m)*k)
  let A := approxMinorBand m X Y
  let E := (univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band A F h n‖)
  let H := ((Nat.log 2 X+1:ℕ):ℝ)^2*120*(1+Real.log (2*(X:ℝ)))/Y
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hY0 : 0<Y := by linarith
  have hX0 : (0:ℝ)<X := by linarith
  have hH : 0 ≤ H := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2*X by linarith)
    dsimp [H]
    positivity
  have hF (b : ZMod m) (hb : b ∈ A) : ‖F b‖ ≤ Real.sqrt (H*(X:ℝ)^2) := by
    obtain ⟨a,q,hq,hcop,ha,hleft,hright⟩ := (mem_filter.mp hb).2
    have hqX := hright.trans (div_le_self hX0.le hY)
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hH (sq_nonneg _))).mpr
    apply (full_triple_minor _ a q hq hcop ha X lo hi y Y hY0 hlo hleft hright).trans
    calc
      _ ≤ ((Nat.log 2 X+1:ℕ):ℝ)^2*(120*(X:ℝ)^2*(1+Real.log (2*(X:ℝ)))/Y) := by gcongr
      _ = _ := by dsimp [H]; ring
  have henergy := PrimeFourier.band_energy A F h hF
  rw [Real.sq_sqrt (mul_nonneg hH (sq_nonneg _))] at henergy
  have hbound := henergy.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg hH (sq_nonneg _)))
  have hbad : (E.card:ℝ)*(η*X)^2 ≤ ∑ n : ZMod m, ‖PrimeFourier.band A F h n‖^2 := by
    calc
      _ = ∑ _n ∈ E, (η*X)^2 := by simp
      _ ≤ ∑ n ∈ E, ‖PrimeFourier.band A F h n‖^2 :=
        sum_le_sum (fun n hn => pow_le_pow_left₀ (mul_nonneg hη.le hX0.le) (mem_filter.mp hn).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun n _ _ => sq_nonneg _)
  change (E.card:ℝ) ≤ _
  have hh : (E.card:ℝ)*η^2 ≤ H*X := by
    apply le_of_mul_le_mul_right (a:=(X:ℝ)^2) _ (by positivity)
    calc
      _ = (E.card:ℝ)*(η*X)^2 := by ring
      _ ≤ _ := hbad.trans hbound
      _ = _ := by ring
  apply (le_div_iff₀ (mul_pos hY0 (sq_pos_of_pos hη))).mpr
  calc
    _ = ((E.card:ℝ)*η^2)*Y := by ring
    _ ≤ (H*X)*Y := mul_le_mul_of_nonneg_right hh hY0.le
    _ = _ := by dsimp [H]; field_simp

/-- Outside the narrow rational neighborhoods, Dirichlet approximation supplies
a denominator in the range used by the complete triple estimate. -/
theorem mem_minor_of_outside_major {m X P : ℕ} [NeZero m] (b : ZMod m)
    (hP : 0 < P) (hPX : P ≤ X) (hout : ∀ (a : ℤ) (q : ℕ), 0 < q → q < P → IsCoprime a (q:ℤ) →
      (P:ℝ)/((q:ℝ)*X) < |(b.val:ℝ)/m-(a:ℝ)/q|) : b ∈ approxMinorBand m X P := by
  let t := (b.val:ℝ)/m
  let B := X/P
  have hB : 0<B := Nat.div_pos hPX hP
  obtain ⟨v,hv,hvB⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  rw [Rat.cast_def] at hv
  have hd : (0:ℝ)<v.den := by exact_mod_cast v.pos
  have hpr : (0:ℝ)<P := by exact_mod_cast hP
  have hxr : (0:ℝ)<X := by exact_mod_cast hP.trans_le hPX
  have hcop : IsCoprime v.num (v.den:ℤ) := by
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced)
  have hfrac : (1:ℝ)/(((B:ℝ)+1)*v.den) ≤ P/((v.den:ℝ)*X) := by
    have he : (X:ℝ) ≤ P*((B:ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ X hP).le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he hd.le]
  have hden : P ≤ v.den := by
    by_contra! h
    exact (not_lt_of_ge (hv.trans hfrac)) (hout v.num v.den v.pos h hcop)
  have hbr : (v.den:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le hvB)
  apply mem_filter.mpr
  refine ⟨mem_univ _,v.num,v.den,v.pos,hcop,hv.trans ?_,by exact_mod_cast hden,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hbr hd.le
  · exact (by exact_mod_cast hvB : (v.den:ℝ) ≤ B).trans Nat.cast_div_le

private theorem residue_grid (M d : ℕ) (hd : 0 < d) (F : ℕ → ℂ) :
    (∑ t ∈ range (M*d), F t) = ∑ a ∈ range d, ∑ m ∈ range M, F (a+d*m) := by
  rw [←sum_product']
  symm
  apply sum_nbij' (fun e : ℕ × ℕ => e.1+d*e.2) (fun t : ℕ => (Nat.mod t d,t/d))
  · rintro ⟨a,m⟩ h
    obtain ⟨ha,hm⟩ := mem_product.mp h
    have hm' := Nat.mul_le_mul_left d (mem_range.mp hm : m+1≤M)
    rw [Nat.mul_succ,Nat.mul_comm d M] at hm'
    apply mem_range.mpr
    change a+d*m < M*d
    have := mem_range.mp ha
    omega
  · intro t ht
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (mem_range.mp ht))⟩
  · rintro ⟨a,m⟩ he
    have ha := mem_range.mp (mem_product.mp he).1
    apply Prod.ext
    · exact (Nat.add_mul_mod_self_left a d m).trans (Nat.mod_eq_of_lt ha)
    · change (a+d*m)/d=m
      rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt ha,zero_add]
  · intro t _
    exact Nat.mod_add_div _ _
  · intro e _
    rfl

private def allowedPairs (d r : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range d)).filter (fun e => Nat.ModEq d (e.1*e.2) r)

private theorem count_allowed (d r : ℕ) (hr : r.Coprime d) : (allowedPairs d r).card ≤ d := by
  have hinj : Set.InjOn (fun e : ℕ × ℕ => e.1) (allowedPairs d r) := by
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy he
    change a=c at he
    subst c
    obtain ⟨hh,hb⟩ := mem_filter.mp hx
    obtain ⟨hh',he⟩ := mem_filter.mp hy
    have hg : (a*b).Coprime d := hb.gcd_eq.trans hr
    have heq := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp hg).1.symm (hb.trans he.symm)
    have hb' : b<d := mem_range.mp (mem_product.mp hh).2
    have he' : e<d := mem_range.mp (mem_product.mp hh').2
    have hres : Nat.mod b d = Nat.mod e d := heq
    have hcast : b=e := (Nat.mod_eq_of_lt hb').symm.trans (hres.trans (Nat.mod_eq_of_lt he'))
    exact Prod.ext rfl hcast
  have hsub : (allowedPairs d r).image Prod.fst ⊆ range d := image_subset_iff.mpr fun e he =>
    (mem_product.mp (mem_filter.mp he).1).1
  rw [←card_image_of_injOn hinj]
  simpa using card_le_card hsub

private def residueBox (M K d a b : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ range M, ∑ n ∈ range K, f (a+d*m)*g (b+d*n)*
    HyperbolaCorrelation.phase (θ*(a+d*m:ℕ)*(b+d*n:ℕ))

def congruenceBilinear (M K d r : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ v ∈ range (M*d), ∑ t ∈ range (K*d), if Nat.ModEq d (v*t) r then
    f v*g t*HyperbolaCorrelation.phase (θ*v*t) else 0

private theorem congruence_boxes (M K d r : ℕ) (hd : 0 < d) (f g : ℕ → ℂ) (θ : ℝ) :
    congruenceBilinear M K d r f g θ = ∑ e ∈ allowedPairs d r, residueBox M K d e.1 e.2 f g θ := by
  rw [congruenceBilinear,residue_grid M d hd,allowedPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  simp_rw [residue_grid K d hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have hbnd (u v : ℕ) : Nat.ModEq d (u+d*v) u := Nat.add_mul_mod_self_left u d v
  by_cases h : Nat.ModEq d (a*b) r
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    have ht := ((hbnd a m).mul (hbnd b n)).trans h
    rw [ite_eq_left ht]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro m _
    apply sum_eq_zero
    intro n _
    rw [ite_eq_right (fun he => h (((hbnd a m).mul (hbnd b n)).symm.trans he))]

private theorem residue_box_energy (M K d a b : ℕ) (hM : 0 < M) (f g : ℕ → ℂ)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖residueBox M K d a b f g θ‖^2 ≤
      (M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K := by
  let u := fun m : ℕ => f (a+d*m)*HyperbolaCorrelation.phase (θ*(a*b:ℕ)+θ*(d*b:ℕ)*m)
  let z := fun n : ℕ => g (b+d*n)*HyperbolaCorrelation.phase (θ*(a*d:ℕ)*n)
  have hI : range M = Icc 0 (M-1) := by ext n; simp only [mem_range,mem_Icc,Nat.zero_le,true_and]; omega
  have hlen : M-1+1-0=M := by omega
  have he : residueBox M K d a b f g θ =
      ∑ m ∈ Icc 0 (M-1), u m*∑ n ∈ range K, z n*clippedColumn (θ*(d:ℝ)^2) (fun _ => 0) (fun _ => M) m n := by
    rw [residueBox,hI]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hcl : 0 ≤ m ∧ m ≤ M := ⟨Nat.zero_le _,(mem_Icc.mp hm).2.trans (Nat.sub_le ..)⟩
    have hcol : clippedColumn (θ*(d:ℝ)^2) (fun _ => 0) (fun _ => M) m n =
        HyperbolaCorrelation.phase (θ*(d:ℝ)^2*m*n) := ite_eq_left hcl
    rw [hcol]
    dsimp only [u,z]
    have hp : θ*((a+d*m:ℕ):ℝ)*((b+d*n:ℕ):ℝ) =
        (θ*(a*b:ℕ)+θ*(d*b:ℕ)*m) + θ*(a*d:ℕ)*n + θ*(d:ℝ)^2*m*n := by push_cast; ring
    rw [hp,HyperbolaCorrelation.phase_add,HyperbolaCorrelation.phase_add]
    ring
  have hu : (∑ m ∈ Icc 0 (M-1), ‖u m‖^2) ≤ (M:ℝ) := by
    rw [←hI]
    calc
      _ ≤ ∑ _m ∈ range M, (1:ℝ)^2 := sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [u,norm_mul,HyperbolaCorrelation.norm_phase,mul_one] using hf (a+d*m)) 2)
      _ = _ := by simp
  have hz : (∑ n ∈ range K, ‖z n‖^2) ≤ (K:ℝ) := calc
    _ ≤ ∑ _n ∈ range K, (1:ℝ)^2 := sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [z,norm_mul,HyperbolaCorrelation.norm_phase,mul_one] using hg (b+d*n)) 2)
    _ = _ := by simp
  have hsub : range K ⊆ Ico 0 (0+K) := by simp
  have hh := clipped_minor_energy (θ*(d:ℝ)^2) v q hq hc ha (fun _ => 0) (fun _ => M)
    0 (M-1) 0 K (range K) hsub u z
  rw [hlen] at hh
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  rw [he]
  apply hh.trans
  gcongr

/-- Type II with an actual product congruence, both coefficients arbitrary.
In each pair of residue classes the remaining bilinear frequency is d squared times theta. -/
theorem long_typeII_residue_energy (M K d r : ℕ) (hM : 0 < M) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖congruenceBilinear M K d r f g θ‖^2 ≤
      (d:ℝ)^2*((M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K) := by
  let B := (M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh (e : ℕ × ℕ) : ‖residueBox M K d e.1 e.2 f g θ‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (residue_box_energy M K d e.1 e.2 hM f g hf hg θ v q hq hc ha)
  have hn : ‖congruenceBilinear M K d r f g θ‖ ≤ (d:ℝ)*Real.sqrt B := by
    rw [congruence_boxes M K d r hd]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _e ∈ allowedPairs d r, Real.sqrt B := sum_le_sum (fun e _ => hh e)
      _ = ((allowedPairs d r).card:ℝ)*Real.sqrt B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count_allowed d r hr) (Real.sqrt_nonneg _)
  simpa only [mul_pow,Real.sq_sqrt hB,B] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The saving is relative to the size d M K of the permitted residue pairs. -/
theorem long_typeII_minor_saving (M K d r : ℕ) (hM : 0 < M) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) (Y : ℝ) (hY : 0 < Y)
    (hYM : Y ≤ M) (hYK : Y ≤ K) (hYq : Y ≤ q) (hqY : (q:ℝ) ≤ (M:ℝ)*K/Y) :
    ‖congruenceBilinear M K d r f g θ‖^2 ≤
      18*((d:ℝ)*M*K)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  let B := (M:ℝ)*K/Y
  let H := 1+Real.log (2*(q:ℝ))
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hM' : (M:ℝ) ≤ B := (le_div_iff₀ hY).mpr (mul_le_mul_of_nonneg_left hYK (Nat.cast_nonneg _))
  have hK' : (K:ℝ) ≤ B := by
    apply (le_div_iff₀ hY).mpr
    rw [mul_comm (M:ℝ) (K:ℝ)]
    exact mul_le_mul_of_nonneg_left hYM (Nat.cast_nonneg _)
  have h₁ : (M:ℝ)*K/q ≤ B := div_le_div_of_nonneg_left (by positivity) hY hYq
  have hBH : B ≤ B*H := le_mul_of_one_le_right (by dsimp [B]; positivity) hH
  have hkH := mul_le_mul_of_nonneg_right hK' (by linarith : 0 ≤ H)
  have hqH := mul_le_mul_of_nonneg_right hqY (by linarith : 0 ≤ H)
  change (q:ℝ)*H ≤ B*H at hqH
  have hsc : (2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*H) ≤ 18*(B*H) := by
    calc
      _ = 4*((M:ℝ)*K/q)+8*((K:ℝ)*H)+2*M+4*((q:ℝ)*H) := by field_simp; ring
      _ ≤ _ := by linarith
  apply (long_typeII_residue_energy M K d r hM hd hr f g hf hg θ v q hq hc ha).trans
  change (d:ℝ)^2*((M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*H))*K) ≤ _
  calc
    _ ≤ (d:ℝ)^2*((M:ℝ)*(18*(B*H))*K) := by gcongr
    _ = _ := by dsimp [B,H]; ring

def scaledDen (q d : ℕ) : ℕ := q/(q.gcd (d^2))

/-- Only moduli sharing a large divisor of q can turn its denominator into one
below Y when the phase is multiplied by the square of the modulus. -/
theorem resonant_moduli_card {q D Y G : ℕ} (hq : 0 < q) (hG : 0 < G) (hcut : Y*G^2 ≤ q) :
    (((Icc 1 D).filter (fun d => scaledDen q d < Y)).card:ℝ) ≤
      (q.divisors.card:ℝ)*D/G := by
  let B := q.divisors.filter (fun h => G ≤ h)
  let A := fun h : ℕ => (range (D+1)).filter (fun d => d ≠ 0 ∧ h ∣ d)
  have hsub : (Icc 1 D).filter (fun d => scaledDen q d < Y) ⊆ B.biUnion A := by
    intro d hd
    obtain ⟨hd,hY⟩ := mem_filter.mp hd
    obtain ⟨hd0,hdD⟩ := mem_Icc.mp hd
    have hg := Nat.gcd_pos_of_pos_left d hq
    have hsq : q.gcd (d^2) ≤ (q.gcd d)^2 := Nat.le_of_dvd (pow_pos hg _) (by
      simpa only [pow_two] using Nat.gcd_mul_right_dvd_mul_gcd q d d)
    have he : scaledDen q d*q.gcd (d^2)=q := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have ht : G ≤ q.gcd d := by
      by_contra! h
      have hs' := hsq.trans (Nat.pow_le_pow_left h.le 2)
      have hlt := (Nat.mul_le_mul_left (scaledDen q d) hs').trans_lt (Nat.mul_lt_mul_of_pos_right hY (pow_pos hG 2))
      omega
    exact mem_biUnion.mpr ⟨q.gcd d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩,ht⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdD),Nat.one_le_iff_ne_zero.mp hd0,Nat.gcd_dvd_right ..⟩⟩
  have hh := (card_le_card hsub).trans (card_biUnion_le (s:=B) (t:=A))
  calc
    _ ≤ ∑ h ∈ B, ((A h).card:ℝ) := by exact_mod_cast hh
    _ ≤ ∑ _h ∈ B, (D:ℝ)/G := by
      apply sum_le_sum
      intro h hm
      rw [show (A h).card = D/h from Nat.card_multiples' D h]
      exact Nat.cast_div_le.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hG)
        (by exact_mod_cast (mem_filter.mp hm).2)) : (D:ℝ)/h ≤ (D:ℝ)/G)
    _ = (B.card:ℝ)*((D:ℝ)/G) := by simp
    _ ≤ (q.divisors.card:ℝ)*((D:ℝ)/G) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) (by positivity)
    _ = _ := by ring

private theorem scaled_fraction {a q d : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    ∃ v : ℤ, IsCoprime v (scaledDen q d:ℤ) ∧
      (a:ℝ)/q*(d:ℝ)^2 = (v:ℝ)/(scaledDen q d) := by
  let t := q.gcd (d^2)
  have ht : 0<t := Nat.gcd_pos_of_pos_left _ hq
  have htq : t ∣ q := Nat.gcd_dvd_left ..
  have htd : t ∣ d^2 := Nat.gcd_dvd_right ..
  have hv : (a*(d^2/t)).Coprime (q/t) :=
    (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd htq) ha).mul_left (Nat.coprime_div_gcd_div_gcd ht).symm
  refine ⟨(a*(d^2/t):ℕ),hv.isCoprime,?_⟩
  change (a:ℝ)/q*(d:ℝ)^2 = ((a*(d^2/t):ℕ):ℝ)/((q/t:ℕ):ℝ)
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_mul,Nat.cast_div htd ht',Nat.cast_pow,Nat.cast_div htq ht']
  field_simp

private theorem congruence_trivial (M K d r : ℕ) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1) (θ : ℝ) :
    ‖congruenceBilinear M K d r f g θ‖ ≤ (d:ℝ)*M*K := by
  have hbox (e : ℕ × ℕ) : ‖residueBox M K d e.1 e.2 f g θ‖ ≤ (M:ℝ)*K := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _m ∈ range M, (K:ℝ) := by
        apply sum_le_sum
        intro m _
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _n ∈ range K, (1:ℝ) := by
            apply sum_le_sum
            intro n _
            simp only [norm_mul,HyperbolaCorrelation.norm_phase,mul_one]
            simpa only [one_mul] using mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
          _ = _ := by simp
      _ = _ := by simp
  rw [congruence_boxes M K d r hd]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _e ∈ allowedPairs d r, (M:ℝ)*K := sum_le_sum (fun e _ => hbox e)
    _ = ((allowedPairs d r).card:ℝ)*((M:ℝ)*K) := by simp
    _ ≤ (d:ℝ)*((M:ℝ)*K) := mul_le_mul_of_nonneg_right (by exact_mod_cast count_allowed d r hr) (by positivity)
    _ = _ := by ring

/-- A modulus average including the resonant divisors. The approximation is
retained for every sublattice in the indicated rational neighborhood. -/
theorem long_typeII_rational_average (D r a q Y G : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (hY : 0 < Y) (hG : 0 < G) (hcut : Y*G^2 ≤ q) (θ : ℝ)
    (hθ : |θ-(a:ℝ)/q| *(D:ℝ)^2 ≤ 1/(q:ℝ)^2)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hu : ∀ d ∈ S, r.Coprime d)
    (M K : ℕ → ℕ) (hM : ∀ d ∈ S, Y ≤ M d) (hK : ∀ d ∈ S, Y ≤ K d)
    (hmax : ∀ d ∈ S, (q:ℝ) ≤ (M d:ℝ)*K d/Y)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hsize : ∀ d ∈ S, (d:ℝ)*M d*K d ≤ B) :
    (∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d r f g θ‖) ≤
      B*((S.card:ℝ)*Real.sqrt (18*(1+Real.log (2*(q:ℝ)))/Y)+(q.divisors.card:ℝ)*D/G) := by
  let C := Real.sqrt (18*(1+Real.log (2*(q:ℝ)))/Y)
  let E := S.filter (fun d => scaledDen q d < Y)
  let A := S.filter (fun d => ¬scaledDen q d < Y)
  let F := fun d : ℕ => ‖congruenceBilinear (M d) (K d) d r f g θ‖
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hgood (d : ℕ) (hd : d ∈ A) : F d ≤ B*C := by
    obtain ⟨hd,hYd⟩ := mem_filter.mp hd
    have hlow : Y ≤ scaledDen q d := by omega
    have hdq := Nat.div_le_self q (q.gcd (d^2))
    change scaledDen q d ≤ q at hdq
    have hd1 := (mem_Icc.mp (hs hd)).1
    obtain ⟨v,hv,he⟩ := scaled_fraction (d:=d) hq ha
    have hk := (mem_Icc.mp (hs hd)).2
    have hx : |θ*(d:ℝ)^2-(v:ℝ)/(scaledDen q d)| ≤ 1/(scaledDen q d:ℝ)^2 := by
      rw [←he,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (d:ℝ))]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) d) (by exact_mod_cast hk : (d:ℝ) ≤ D) 2) (abs_nonneg _)).trans
      apply hθ.trans
      exact one_div_le_one_div_of_le (by exact_mod_cast pow_pos (hY.trans_le hlow) 2)
        (by exact_mod_cast Nat.pow_le_pow_left hdq 2)
    have hb := long_typeII_minor_saving (M d) (K d) d r (hY.trans_le (hM d hd)) hd1 (hu d hd)
      f g hf hg θ v _ (hY.trans_le hlow) hv hx Y hYr (by exact_mod_cast hM d hd) (by exact_mod_cast hK d hd)
      (by exact_mod_cast hlow) ((by exact_mod_cast hdq : (scaledDen q d:ℝ) ≤ q).trans (hmax d hd))
    have hB' := hsize d hd
    have hdp : (0:ℝ) < scaledDen q d := by exact_mod_cast hY.trans_le hlow
    have hl : Real.log (2*(scaledDen q d:ℝ)) ≤ Real.log (2*(q:ℝ)) :=
      Real.log_le_log (mul_pos (by norm_num) hdp)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdq) (by norm_num))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hC)).mp
    rw [mul_pow,show C^2 = 18*(1+Real.log (2*(q:ℝ)))/Y from Real.sq_sqrt (by positivity)]
    apply hb.trans
    calc
      _ ≤ 18*((d:ℝ)*M d*K d)^2*(1+Real.log (2*(q:ℝ)))/Y := by gcongr
      _ ≤ 18*B^2*(1+Real.log (2*(q:ℝ)))/Y := by gcongr
      _ = _ := by ring
  have hbad (d : ℕ) (hd : d ∈ E) : F d ≤ B :=
    (congruence_trivial (M d) (K d) d r (mem_Icc.mp (hs (mem_filter.mp hd).1)).1
      (hu _ (mem_filter.mp hd).1) f g hf hg θ).trans (hsize _ (mem_filter.mp hd).1)
  have hEc : (E.card:ℝ) ≤ (q.divisors.card:ℝ)*D/G := by
    apply le_trans _ (resonant_moduli_card hq hG hcut)
    exact_mod_cast card_le_card (filter_subset_filter _ hs)
  have hAc : (A.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le ..
  change (∑ d ∈ S,F d) ≤ B*((S.card:ℝ)*C+(q.divisors.card:ℝ)*D/G)
  rw [←sum_filter_add_sum_filter_not S (fun d => scaledDen q d < Y) F]
  calc
    _ ≤ (∑ _d ∈ E, B) + ∑ _d ∈ A, B*C := add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ = (E.card:ℝ)*B+(A.card:ℝ)*(B*C) := by simp
    _ ≤ ((q.divisors.card:ℝ)*D/G)*B+(S.card:ℝ)*(B*C) := by gcongr
    _ = _ := by ring

end SwitchedArcs

namespace ConductorArcs
open Finset OAI.LargePrimeGaps

private def primeMass (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ) (d : ℕ) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive, F d ψ

private theorem primeMass_nonneg (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ)
    (hF : ∀ d ψ, 0 ≤ F d ψ) (d : ℕ) : 0 ≤ primeMass F d :=
  sum_nonneg (fun ψ _ => hF d ψ)

private theorem primitive_band (Q R : ℕ) (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ)
    (hF : ∀ d ψ, 0 ≤ F d ψ) :
    (R:ℝ)*(∑ d ∈ Ioc R Q, primeMass F d / d.totient) ≤
      primitiveCharacterMean Q (fun d ψ => F (d.val+1) ψ) := by
  have hset : (Icc 1 Q).filter (fun d => R<d) = Ioc R Q := by
    ext d
    simp only [mem_filter,mem_Icc,mem_Ioc]
    omega
  rw [←hset,sum_filter,sum_Icc_one_eq_sum_fin,mul_sum]
  apply sum_le_sum
  intro q _
  let d := q.val+1
  change (R:ℝ)*(if R<d then primeMass F d/d.totient else 0) ≤
    (d:ℝ)/d.totient * primeMass F d
  by_cases h : R < d
  · rw [ite_eq_left h]
    have hd : (R:ℝ) ≤ d := by exact_mod_cast h.le
    calc
      _ ≤ (d:ℝ)*(primeMass F d/d.totient) :=
        mul_le_mul_of_nonneg_right hd (div_nonneg (primeMass_nonneg F hF d) (Nat.cast_nonneg _))
      _ = _ := by ring
  · simp only [ite_eq_right h,mul_zero]
    exact mul_nonneg (by positivity) (primeMass_nonneg F hF d)

private def coprimeMask {M : ℕ} (k : ℕ) (a : Fin M → ℂ) : Fin M → ℂ :=
  sequenceMask (fun i => i.val.Coprime k) a

private theorem reduce_value {q : ℕ} (χ : DirichletCharacter ℂ q) (i : ℕ) :
    χ (i:ZMod q) =
      if i.Coprime (q/χ.conductor) then χ.primitiveCharacter (i:ZMod χ.conductor) else 0 := by
  have hprod := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hcop : i.Coprime q ↔ i.Coprime χ.conductor ∧ i.Coprime (q/χ.conductor) := by
    rw [←Nat.coprime_mul_iff_right,hprod]
  by_cases h : i.Coprime q
  · rw [ite_eq_left ((hcop.mp h).2)]
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime h.isCoprime).symm
  · rw [χ.map_nonunit (fun hi => h ((ZMod.isUnit_iff_coprime i q).mp hi))]
    split_ifs with hk
    · exact (χ.primitiveCharacter.map_nonunit (fun hi => h (hcop.mpr ⟨(ZMod.isUnit_iff_coprime ..).mp hi,hk⟩))).symm
    · rfl

private theorem reduce_triangle {M N q : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ)
    (t : Fin M → ℕ) (χ : DirichletCharacter ℂ q) :
    triangularCharacterSum a b t χ = triangularCharacterSum (coprimeMask (q/χ.conductor) a)
      (coprimeMask (q/χ.conductor) b) t χ.primitiveCharacter := by
  unfold triangularCharacterSum
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  rw [reduce_value χ m.val,reduce_value χ n.val]
  by_cases hm : m.val.Coprime (q/χ.conductor) <;> by_cases hn : n.val.Coprime (q/χ.conductor) <;>
    simp [coprimeMask,sequenceMask,hm,hn]

private def maskedTriMass {M N : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)
    (k d : ℕ) : ℝ :=
  primeMass (fun _ ψ => ‖triangularCharacterSum (coprimeMask k a) (coprimeMask k b) t ψ‖) d

private theorem maskedTriMass_nonneg {M N : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ)
    (t : Fin M → ℕ) (k d : ℕ) : 0 ≤ maskedTriMass a b t k d :=
  primeMass_nonneg _ (fun _ _ => norm_nonneg _) _

private theorem induced_band {M N q : ℕ} (hq : 0 < q) (R : ℕ)
    (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖triangularCharacterSum a b t χ‖) ≤
      ∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), maskedTriMass a b t (q/d) d := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  let I := q.divisors.filter (fun d => d ∈ Ioc R (2*R))
  let V := I.sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  let f : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) := fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let g : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun x => if h : x.1 ∣ q then DirichletCharacter.changeLevel h x.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : g (f χ) = χ := by
    dsimp [f,g]
    rw [dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  let v := fun x : Sigma (DirichletCharacter ℂ) =>
    ‖triangularCharacterSum (coprimeMask (q/x.1) a) (coprimeMask (q/x.1) b) t x.2‖
  have hh (χ : DirichletCharacter ℂ q) : ‖triangularCharacterSum a b t χ‖ = v (f χ) :=
    congrArg norm (reduce_triangle a b t χ)
  have hinj : Function.Injective f := (show Function.LeftInverse g f from hleft).injective
  change (∑ χ ∈ S, ‖triangularCharacterSum a b t χ‖) ≤ _
  calc
    _ = ∑ x ∈ S.image f, v x := by rw [sum_image hinj.injOn]; exact sum_congr rfl (fun χ _ => hh χ)
    _ ≤ ∑ x ∈ V, v x := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
      apply image_subset_iff.mpr
      intro χ hχ
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
        (mem_filter.mp hχ).2⟩,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
    _ = _ := by rw [show V = I.sigma _ from rfl,sum_sigma]; rfl

private theorem regroup_moduli (Q R : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ k d, 0 ≤ F k d) :
    (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), F (q/d) d)/q.totient) ≤
      ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ)) * (∑ d ∈ Ioc R (2*R), F k d/d.totient) := by
  let S := (Icc 1 Q).sigma fun q => q.divisors.filter (fun d => d ∈ Ioc R (2*R))
  let V := (Icc 1 Q) ×ˢ Ioc R (2*R)
  let e : ((q : ℕ) × ℕ) → ℕ × ℕ := fun x => (x.1/x.2,x.2)
  let f := fun x : ℕ × ℕ => (1/(x.1.totient:ℝ))*(F x.1 x.2/x.2.totient)
  have hinj : Set.InjOn e S := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨_,hd⟩ := mem_sigma.mp hx
    obtain ⟨_,hd'⟩ := mem_sigma.mp hy
    have hdq := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hdq' := (Nat.mem_divisors.mp (mem_filter.mp hd').1).1
    obtain ⟨hk,hdd⟩ := Prod.mk.inj he
    dsimp only at hk hdd
    subst d'
    change d ∣ q at hdq
    change d ∣ q' at hdq'
    have hqq : q=q' := by calc
      q = (q/d)*d := (Nat.div_mul_cancel hdq).symm
      _ = (q'/d)*d := by rw [hk]
      _ = q' := Nat.div_mul_cancel hdq'
    subst q'
    rfl
  have hV : S.image e ⊆ V := by
    apply image_subset_iff.mpr
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    obtain ⟨hdq,hR⟩ := mem_filter.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq).1 hq1
    have hdle := Nat.le_of_dvd hq1 (Nat.mem_divisors.mp hdq).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdle hd0,(Nat.div_le_self _ _).trans hqQ⟩,hR⟩
  calc
    _ ≤ ∑ x ∈ S, f (e x) := by
      dsimp only [S]
      rw [sum_sigma]
      apply sum_le_sum
      intro q hq
      rw [sum_div]
      apply sum_le_sum
      intro d hd
      have hq0 := (mem_Icc.mp hq).1
      have hdq := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hd0 := Nat.pos_of_dvd_of_pos hdq hq0
      have hk0 := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
      have hphi := Nat.totient_super_multiplicative d (q/d)
      rw [Nat.mul_div_cancel' hdq] at hphi
      calc
        _ ≤ F (q/d) d / ((d.totient:ℝ)*(q/d).totient) :=
          div_le_div_of_nonneg_left (hF _ _) (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hd0)
            (by exact_mod_cast Nat.totient_pos.mpr hk0)) (by exact_mod_cast hphi)
        _ = _ := by dsimp [f,e]; ring
    _ = ∑ x ∈ S.image e, f x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ V, f x := sum_le_sum_of_subset_of_nonneg hV (fun x _ _ =>
        mul_nonneg (by positivity) (div_nonneg (hF _ _) (Nat.cast_nonneg _)))
    _ = _ := by simp only [V,sum_product,f,mul_sum]

/-- The large-conductor contribution is averaged over all moduli, with the exact
imprimitive character and the variable cutoff in each row. -/
theorem long_modulus_character_band (Q R M N j : ℕ) (hR : 0 < R) (hj : N ≤ 2^j)
    (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖triangularCharacterSum a b t χ‖)/q.totient) ≤
      (harmonic Q:ℝ)^2*(((j:ℝ)+1)*sieveBilinearConstant (2*R) M N*sequenceSize a*sequenceSize b/(R:ℝ)) := by
  let C := ((j:ℝ)+1)*sieveBilinearConstant (2*R) M N*sequenceSize a*sequenceSize b/(R:ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hs := sieveBilinearConstant_nonneg (2*R) M N
    have ha := sequenceSize_nonneg a
    have hb := sequenceSize_nonneg b
    positivity
  have hb (k : ℕ) : (∑ d ∈ Ioc R (2*R), maskedTriMass a b t k d/d.totient) ≤ C := by
    have h := primitive_band (2*R) R (fun _ ψ => ‖triangularCharacterSum (coprimeMask k a) (coprimeMask k b) t ψ‖)
      (fun _ _ => norm_nonneg _)
    have hbnd := triangular_primitive_mean_le (2*R) M N j hj (coprimeMask k a) (coprimeMask k b) t
    apply (le_div_iff₀ (by exact_mod_cast hR : (0:ℝ)<R)).mpr
    rw [mul_comm]
    apply (h.trans hbnd).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (by
      exact mul_nonneg (by positivity) (sieveBilinearConstant_nonneg ..))) (sequenceMask_size_le _ _)
      (sequenceSize_nonneg _) (by
        exact mul_nonneg (mul_nonneg (by positivity) (sieveBilinearConstant_nonneg ..)) (sequenceSize_nonneg _))
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), maskedTriMass a b t (q/d) d)/q.totient := by
      apply sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_right (induced_band (mem_Icc.mp hq).1 R a b t) (Nat.cast_nonneg _)
    _ ≤ _ := regroup_moduli Q R _ (maskedTriMass_nonneg a b t)
    _ ≤ ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ))*C :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k) (by positivity))
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (sum_totient_reciprocal_le Q) hC

open SwitchedArcs

private theorem fin_cutoff {M : ℕ} (s : Finset ℕ) (hs : s ⊆ range M) (f : ℕ → ℂ) :
    (∑ n : Fin M, if n.val ∈ s then f n.val else 0) = ∑ n ∈ s, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ s then f n else 0),←sum_filter]
  congr 1
  ext n
  exact (mem_filter).trans ⟨And.right,fun hn => ⟨hs hn,hn⟩⟩

private def twistSeq {s : ℕ} (ψ : DirichletCharacter ℂ s) (B : Finset ℕ) (M : ℕ) : Fin M → ℂ :=
  fun n => if n.val ∈ B then ψ (n.val:ZMod s) else 0

private theorem twistSize {s : ℕ} (ψ : DirichletCharacter ℂ s) (B : Finset ℕ) (M : ℕ) :
    sequenceSize (twistSeq ψ B M) ≤ Real.sqrt M := by
  apply (sequenceSize_le_of_norm_le _ zero_le_one (fun n => ?_)).trans_eq (mul_one _)
  by_cases hn : n.val ∈ B
  · simpa only [twistSeq,ite_eq_left hn] using ψ.norm_le_one (n.val:ZMod s)
  · simp [twistSeq,hn]

private theorem triangle_interval {s q : ℕ} (ψ : DirichletCharacter ℂ s) (χ : DirichletCharacter ℂ q)
    (X lo hi y L U V W : ℕ) :
    let S := (Icc V W).filter (primePair lo hi y)
    let P := (Icc L U).filter Nat.Prime
    let a := twistSeq ψ S (W+1)
    let b := twistSeq ψ P (U+1)
    let t := fun n : Fin (W+1) => X/n.val+1
    (∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)) =
      triangularCharacterSum a b t χ -
      triangularCharacterSum a b (fun n => min (t n) (largerFactor n.val)) χ := by
  let S := (Icc V W).filter (primePair lo hi y)
  let P := (Icc L U).filter Nat.Prime
  let G := fun n c : ℕ => ψ ((c*n:ℕ):ZMod s)*χ ((c*n:ℕ):ZMod q)
  let H := fun n c : ℕ => if largerFactor n ≤ c ∧ c*n ≤ X then G n c else 0
  have hs : S ⊆ range (W+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)
  have hp : P ⊆ range (U+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)
  have hsum : (∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)) =
      ∑ n ∈ S, ∑ c ∈ P, H n c := by
    rw [tripleValues,sum_image (tripleRows_prod_injective ..),tripleRows,sum_filter,sum_product,sum_comm]
    apply sum_congr rfl
    intro n _
    rw [show P = (Icc L U).filter Nat.Prime from rfl,sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hc : c.Prime <;> simp [H,G,hc]
  rw [hsum]
  dsimp only
  rw [←fin_cutoff S hs (fun n => ∑ c ∈ P, H n c)]
  unfold triangularCharacterSum
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.val ∈ S
  · rw [ite_eq_left hn,←fin_cutoff P hp (H n.val),←sum_sub_distrib]
    have hm := (mem_filter.mp hn).2
    have hn0 : 0<n.val := by
      obtain ⟨ha,hb,_⟩ := hm
      rw [←Nat.mul_div_cancel' (Nat.minFac_dvd n.val)]
      exact Nat.mul_pos ha.pos hb.pos
    apply sum_congr rfl
    intro c _
    change (if c.val ∈ P then H n.val c.val else 0) =
      (if c.val < X/n.val+1 then twistSeq ψ S _ n * twistSeq ψ P _ c * χ (n.val:ZMod q)*χ (c.val:ZMod q) else 0) -
      (if c.val < min (X/n.val+1) (largerFactor n.val) then twistSeq ψ S _ n * twistSeq ψ P _ c * χ (n.val:ZMod q)*χ (c.val:ZMod q) else 0)
    have hdiv : c.val*n.val ≤ X ↔ c.val < X/n.val+1 :=
      (Nat.le_div_iff_mul_le hn0).symm.trans (by omega)
    have hG : G n.val c.val =
        ψ (n.val:ZMod s)*ψ (c.val:ZMod s)*χ (n.val:ZMod q)*χ (c.val:ZMod q) := by
      simp only [G,Nat.cast_mul,map_mul]
      ring
    have hlt : c.val < largerFactor n.val ↔ ¬largerFactor n.val ≤ c.val := by omega
    by_cases hc : c.val ∈ P <;> by_cases ht : c.val < X/n.val+1 <;> by_cases hl : largerFactor n.val ≤ c.val <;>
      simp only [H,hdiv,hG,twistSeq,lt_min_iff,hlt,hn,hc,ht,hl,ite_true,ite_false,
        and_self,and_false,and_true,not_true_eq_false,not_false_eq_true,
        zero_mul,mul_zero,sub_self,sub_zero]
  · rw [ite_eq_right hn,←sum_sub_distrib]
    symm
    apply sum_eq_zero
    intro c _
    change (if _ then twistSeq ψ S _ n * _ * _ * _ else 0) -
      (if _ then twistSeq ψ S _ n * _ * _ * _ else 0) = 0
    simp [twistSeq,hn]

/-- High-conductor terms for all moduli through Q and the genuine switched
triples, including a fixed Dirichlet twist of any level. -/
theorem triple_major_high_conductors (Q R j X lo hi y L U V W : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    {s : ℕ} (ψ : DirichletCharacter ℂ s) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)),
        ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖)/q.totient) ≤
        2*(harmonic Q:ℝ)^2*(((j:ℝ)+1)*sieveBilinearConstant (2*R) (W+1) (U+1)*
          Real.sqrt (W+1:ℕ)*Real.sqrt (U+1:ℕ)/(R:ℝ)) := by
  let S := (Icc V W).filter (primePair lo hi y)
  let P := (Icc L U).filter Nat.Prime
  let a := twistSeq ψ S (W+1)
  let b := twistSeq ψ P (U+1)
  let t := fun n : Fin (W+1) => X/n.val+1
  let v := fun n : Fin (W+1) => min (t n) (largerFactor n.val)
  let T := fun (h : Fin (W+1) → ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) => ‖triangularCharacterSum a b h χ‖
  let band := fun q : ℕ => (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  have hpt (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖ ≤ T t q χ + T v q χ := by
    rw [triangle_interval]
    exact norm_sub_le ..
  have hsum := add_le_add (long_modulus_character_band Q R _ _ j hR hj a b t)
    (long_modulus_character_band Q R _ _ j hR hj a b v)
  have ha := twistSize ψ S (W+1)
  have hb := twistSize ψ P (U+1)
  have hb0 := sequenceSize_nonneg b
  have hf := sieveBilinearConstant_nonneg (2*R) (W+1) (U+1)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, (T t q χ + T v q χ))/q.totient :=
      sum_le_sum (fun q _ => div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => hpt q χ)) (Nat.cast_nonneg _))
    _ = (∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, T t q χ)/q.totient) +
        ∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, T v q χ)/q.totient := by simp only [sum_add_distrib,add_div]
    _ ≤ _ := hsum
    _ ≤ _ := by
      rw [←two_mul,mul_assoc (2:ℝ)]
      gcongr

/-- After division by the conductor radius the three terms are respectively
controlled by its lower cutoff, the two factor lengths, and its upper cutoff. -/
private theorem conductor_sieve_size {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (R M N : ℕ) (hR : 0 < R) (hMN : (M:ℝ)*N ≤ 4*X)
    (hM : (M:ℝ)*Y^2 ≤ 4*X) (hN : (N:ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) :
    sieveBilinearConstant (2*R) M N*Real.sqrt M*Real.sqrt N/(R:ℝ) ≤
      (4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*X/Y := by
  let H := (harmonic ((2*R)^2):ℝ)
  have hH : 0 ≤ H := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg _
  have hRr : (0:ℝ)<R := by exact_mod_cast hR
  have hs := sqrt_bilinear_hyperbolic_bound (m:=(M:ℝ)) (n:=(N:ℝ)) (x:=X) (t:=Y^2)
    (z:=((2*R:ℕ):ℝ)^2*H) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX (by positivity)
    (by positivity) hMN hM hN
  rw [Real.sqrt_sq hY.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hs
  have hc : (R:ℝ)*Real.sqrt X ≤ X/Y := (le_div_iff₀ hY).mpr (by
    calc
      _ = ((R:ℝ)*Y)*Real.sqrt X := by ring
      _ ≤ Real.sqrt X*Real.sqrt X := mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hX)
  have hXR : X/(R:ℝ) ≤ X/Y := div_le_div_of_nonneg_left hX hY hr
  apply (div_le_div_of_nonneg_right hs hRr.le).trans
  change _ ≤ (4+16*Real.sqrt H+8*H)*X/Y
  push_cast
  calc
    _ = 4*(X/(R:ℝ)) + 16*Real.sqrt H*(X/Y) + 8*H*((R:ℝ)*Real.sqrt X) := by field_simp; ring
    _ ≤ 4*(X/Y) + 16*Real.sqrt H*(X/Y) + 8*H*(X/Y) := by gcongr
    _ = _ := by ring

theorem triple_major_high_saving (Q R j X lo hi y L U V W : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    (Y : ℝ) (hY : 0 < Y) (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) {s : ℕ} (ψ : DirichletCharacter ℂ s) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)),
        ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖)/q.totient) ≤
      2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y) := by
  apply (triple_major_high_conductors Q R j X lo hi y L U V W hR hj ψ).trans
  have hh := conductor_sieve_size (Nat.cast_nonneg X) hY R (W+1) (U+1) hR hMN hM hN hr hQ
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)) using 1
  ring

def residueProjection {d : ℕ} (B : Finset (DirichletCharacter ℂ d)) (r k : ℕ) : ℂ :=
  (d.totient:ℂ)⁻¹*∑ χ ∈ B, χ ((r:ZMod d)⁻¹)*χ (k:ZMod d)

theorem full_residue_projection {d : ℕ} (hd : 0 < d) (r k : ℕ) (hr : r.Coprime d) :
    residueProjection (univ : Finset (DirichletCharacter ℂ d)) r k =
      if Nat.ModEq d r k then 1 else 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [residueProjection,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime ..).mpr hr)]
  have he := @ZMod.natCast_eq_natCast_iff r k d
  have hφ : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  by_cases h : Nat.ModEq d r k
  · simp [he.mpr h,h,hφ]
  · have hne : (r:ZMod d) ≠ (k:ZMod d) := fun e => h (he.mp e)
    rw [ite_eq_right hne,ite_eq_right h,mul_zero]

def largeConductorWeight (Q R r k : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 Q, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
    (fun χ => χ.conductor ∈ Ioc R (2*R))) r k

private theorem project_sum_le {s : ℕ} (ψ : DirichletCharacter ℂ s) (A : Finset ℕ) (Q R r : ℕ)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) :
    ‖∑ k ∈ A, ψ (k:ZMod s)*largeConductorWeight Q R r k w‖ ≤
      ∑ d ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖∑ k ∈ A, ψ (k:ZMod s)*χ (k:ZMod d)‖)/d.totient := by
  let B := fun d : ℕ => (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  let F := fun (d : ℕ) (χ : DirichletCharacter ℂ d) => ∑ k ∈ A, ψ (k:ZMod s)*χ (k:ZMod d)
  have he : (∑ k ∈ A, ψ (k:ZMod s)*largeConductorWeight Q R r k w) =
      ∑ d ∈ Icc 1 Q, w d*(d.totient:ℂ)⁻¹*∑ χ ∈ B d, χ ((r:ZMod d)⁻¹)*F d χ := by
    simp only [largeConductorWeight,residueProjection,F,B,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro d hd
  simp only [norm_mul,norm_inv,Complex.norm_natCast]
  rw [div_eq_inv_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw d hd) (inv_nonneg.mpr (Nat.cast_nonneg d.totient : (0:ℝ) ≤ _))
  · apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one ..)

private theorem triple_prefix (T X lo hi y L U V W : ℕ) (hTX : T ≤ X) :
    (tripleValues X lo hi y L U V W).filter (fun k => k ≤ T) = tripleValues T lo hi y L U V W := by
  ext k
  constructor
  · intro h
    obtain ⟨hk,ht⟩ := mem_filter.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    obtain ⟨hp,hc,hbc,_⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨hp,hc,hbc,ht⟩,rfl⟩
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hc,hbc,ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨hp,hc,hbc,ht.trans hTX⟩,rfl⟩,ht⟩

private theorem phase_partial_sums {X : ℕ} (θ : ℝ) (g : ℕ → ℂ) {C : ℝ}
    (hg : ∀ T ≤ X, ‖∑ k ∈ range (T+1), g k‖ ≤ C) :
    ‖∑ k ∈ range (X+1), OAI.Problem337.RealPhase.phase (θ*k)*g k‖ ≤
      (1+2*Real.pi*|θ| *X)*C := by
  let f := fun k : ℕ => OAI.Problem337.RealPhase.phase (θ*k)
  have hdiff (k : ℕ) : ‖f (k+1)-f k‖ ≤ 2*Real.pi*|θ| := by
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,OAI.Problem337.RealPhase.phase_add,
      ←mul_sub_one,norm_mul,OAI.Problem337.RealPhase.norm_phase,one_mul]
    simpa only [OAI.Problem337.RealPhase.phase,Real.norm_eq_abs,abs_mul,abs_two,
      abs_of_pos Real.pi_pos] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*θ))
  have h := sum_range_by_parts (R:=ℂ) f g (X+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  change ‖∑ k ∈ range (X+1), f k*g k‖ ≤ _
  rw [h]
  apply (norm_sub_le ..).trans
  rw [norm_mul,show ‖f X‖=1 from OAI.Problem337.RealPhase.norm_phase _,one_mul]
  apply (add_le_add (hg X le_rfl) ((norm_sum_le ..).trans ?_)).trans_eq (show C+(X:ℝ)*(2*Real.pi*|θ| *C)=_ by ring)
  calc
    _ ≤ ∑ _k ∈ range X, (2*Real.pi*|θ|)*C := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hdiff k) (hg k (mem_range.mp hk).le) (norm_nonneg _) (by positivity)
    _ = _ := by simp

/-- A continuous frequency displacement and the shifted progression weight are
both present. Each modulus may have its own signed coefficient. -/
theorem triple_major_projection (Q R j X lo hi y L U V W r : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    (Y : ℝ) (hY : 0 < Y) (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) {s : ℕ} (ψ : DirichletCharacter ℂ s)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) (θ : ℝ) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, OAI.Problem337.RealPhase.phase (θ*k)*
      (ψ (k:ZMod s)*largeConductorWeight Q R r k w)‖ ≤
      (1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y)) := by
  let A := tripleValues X lo hi y L U V W
  let F := fun k : ℕ => ψ (k:ZMod s)*largeConductorWeight Q R r k w
  let g := fun k : ℕ => if k ∈ A then F k else 0
  have he (T : ℕ) (hTX : T ≤ X) : (range (T+1)).filter (fun k => k ∈ A) = tripleValues T lo hi y L U V W := by
    rw [←triple_prefix T X lo hi y L U V W hTX]
    ext k
    simp only [mem_filter,mem_range,A,Nat.lt_succ_iff]
    exact and_comm
  have hscale := conductor_sieve_size (Nat.cast_nonneg X) hY R (W+1) (U+1) hR hMN hM hN hr hQ
  have hprefix (T : ℕ) (hTX : T ≤ X) :
      ‖∑ k ∈ range (T+1), g k‖ ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y) := by
    change ‖∑ k ∈ range (T+1), if k ∈ A then F k else 0‖ ≤ _
    rw [←sum_filter,he T hTX]
    apply (project_sum_le ψ _ Q R r w hw).trans
    apply (triple_major_high_conductors Q R j T lo hi y L U V W hR hj ψ).trans
    convert mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)) using 1
    ring
  have h := phase_partial_sums θ g hprefix
  simpa only [g,mul_ite,mul_zero,←sum_filter,he X le_rfl,F] using h

private theorem periodic_weight_sum {s : ℕ} [NeZero s] (A : Finset ℕ) (f : ℕ → ℂ)
    (hA : ∀ k ∈ A, k.Coprime s) (u : ZMod s → ℂ) (hu : ∀ r, ‖u r‖ ≤ 1) {C : ℝ}
    (hC : 0 ≤ C) (ht : ∀ ψ : DirichletCharacter ℂ s, ‖∑ k ∈ A, ψ (k:ZMod s)*f k‖ ≤ C) :
    ‖∑ k ∈ A, u (k:ZMod s)*f k‖ ≤ (s:ℝ)*C := by
  let T := fun r : ZMod s => A.filter (fun k : ℕ => (k:ZMod s)=r)
  have hf (r : ZMod s) : ‖∑ k ∈ T r, f k‖ ≤ C := by
    by_cases hr : IsUnit r
    · have he : (∑ k ∈ T r, f k) = (s.totient:ℂ)⁻¹*
          ∑ χ : DirichletCharacter ℂ s, χ r⁻¹ * (∑ k ∈ A, χ (k:ZMod s)*f k) := by
        change (∑ k ∈ A.filter _, f k) = _
        rw [sum_filter]
        simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro k _
        calc
          _ = ((s.totient:ℂ)⁻¹*(∑ χ : DirichletCharacter ℂ s, χ r⁻¹*χ (k:ZMod s)))*f k := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
            have hφ : (s.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos s)).ne'
            by_cases hk : (k:ZMod s)=r
            · simp [hk,hφ]
            · simp [hk,Ne.symm hk]
          _ = _ := by simp only [sum_mul,mul_sum]; apply sum_congr rfl; intro χ _; ring
      rw [he,norm_mul,norm_inv,Complex.norm_natCast]
      have hn : (Fintype.card (DirichletCharacter ℂ s):ℝ) = s.totient := by
        have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ s
        rw [Nat.card_eq_fintype_card] at hc
        exact_mod_cast hc
      have hsum : ‖∑ χ : DirichletCharacter ℂ s, χ r⁻¹ * (∑ k ∈ A, χ (k:ZMod s)*f k)‖ ≤ (s.totient:ℝ)*C := by
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _χ : DirichletCharacter ℂ s, C := by
            apply sum_le_sum
            intro χ _
            rw [norm_mul]
            simpa only [one_mul] using mul_le_mul (χ.norm_le_one _) (ht χ) (norm_nonneg _) zero_le_one
          _ = _ := by simp [hn]
      have hφ : (s.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos s)).ne'
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
    · have he : T r = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro k hk
        obtain ⟨hk,he⟩ := mem_filter.mp hk
        exact hr (he ▸ (ZMod.isUnit_iff_coprime k s).mpr (hA k hk)))
      simpa only [he,sum_empty,norm_zero] using hC
  have ht' : (∑ k ∈ A, u (k:ZMod s)*f k) = ∑ r : ZMod s, u r*∑ k ∈ T r, f k := by
    rw [←sum_fiberwise_of_maps_to (fun k (_ : k ∈ A) => mem_univ (k:ZMod s)) (fun k => u (k:ZMod s)*f k)]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  rw [ht']
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _r : ZMod s, C := by
      apply sum_le_sum
      intro r _
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hu r) (hf r) (norm_nonneg _) zero_le_one
    _ = _ := by simp [ZMod.card]

private theorem product_coprime {X lo hi y L U V W s : ℕ} (hs : 0<s) (hslo : s ≤ lo)
    (k : ℕ) (hk : k ∈ tripleValues X lo hi y L U V W) : k.Coprime s := by
  obtain ⟨⟨c,m⟩,h,rfl⟩ := mem_image.mp hk
  obtain ⟨hp,hc,hbc,_⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hlo,_,hab,_⟩ := (mem_filter.mp (mem_product.mp hp).2).2
  have hh {p : ℕ} (hp : p.Prime) (h : lo < p) : p.Coprime s :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_lt_of_ge (Nat.le_of_dvd hs hd)) (hslo.trans_lt h))
  have hm := (hh ha hlo).mul_left (hh hb (hlo.trans_le hab))
  change (m.minFac*largerFactor m).Coprime s at hm
  rw [show m.minFac*largerFactor m=m from Nat.mul_div_cancel' (Nat.minFac_dvd _)] at hm
  exact (hh hc (hlo.trans_le (hab.trans hbc))).mul_left hm

private theorem phase_period (a : ℤ) {s : ℕ} (hs : 0<s) (k : ℕ) :
    OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*k) =
      OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*(Nat.mod k s)) := by
  have he : ((a:ℝ)/s)*k = ((a:ℝ)/s)*Nat.mod k s + ((a*((k/s:ℕ):ℤ):ℤ):ℝ) := by
    have hk : (k:ℝ) = (Nat.mod k s:ℕ)+(s:ℝ)*(k/s:ℕ) := by exact_mod_cast (Nat.mod_add_div k s).symm
    have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [Int.cast_mul,Int.cast_natCast]
    conv_lhs => rw [hk]
    field_simp
  have hint (z : ℤ) : OAI.Problem337.RealPhase.phase z = 1 := by
    rw [OAI.Problem337.RealPhase.phase,←OAI.Problem337.VaughanBilinear.phase_eq_geometric_phase,
      OAI.Problem337.VaughanBilinear.phase_int]
  rw [he,OAI.Problem337.RealPhase.phase_add,hint,mul_one]

/-- The high-conductor projection of the shifted sieve on a major arc centered
at any rational of denominator at most the smallest permitted prime factor. -/
theorem triple_rational_major_arc (Q R j X lo hi y L U V W r s : ℕ)
    (hs : 0 < s) (hslo : s ≤ lo) (a : ℤ) (θ : ℝ)
    (hR : 0 < R) (hj : U+1 ≤ 2^j) (Y : ℝ) (hY : 0 < Y)
    (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)*
      largeConductorWeight Q R r k w‖ ≤
      (s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y))) := by
  let : NeZero s := ⟨hs.ne'⟩
  let A := tripleValues X lo hi y L U V W
  let f := fun k : ℕ => OAI.Problem337.RealPhase.phase (θ*k)*largeConductorWeight Q R r k w
  let u := fun z : ZMod s => OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*z.val)
  have he (k : ℕ) : OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)*largeConductorWeight Q R r k w =
      u (k:ZMod s)*f k := by
    dsimp only [u,f]
    rw [add_mul,OAI.Problem337.RealPhase.phase_add,phase_period a hs k,ZMod.val_natCast,mul_assoc]
    rfl
  simp_rw [he]
  apply periodic_weight_sum A f (product_coprime hs hslo) u (fun _ => (OAI.Problem337.RealPhase.norm_phase _).le) (by
    have hH := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg ((2*R)^2)
    positivity)
  intro ψ
  have hh := triple_major_projection Q R j X lo hi y L U V W r hR hj Y hY hMN hM hN hr hQ ψ w hw θ
  convert hh using 2
  apply sum_congr rfl
  intro k _
  dsimp [f]
  ring

def roughModulus (P d : ℕ) : Prop := ∀ p ∈ d.primeFactors, P < p

theorem nonprincipal_conductor_large {P d : ℕ} (hd : 0<d) (hrough : roughModulus P d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) : P < χ.conductor := by
  let : NeZero d := ⟨hd.ne'⟩
  have hne : χ.conductor ≠ 1 := fun he => hχ (χ.eq_one_iff_conductor_eq_one.mpr he)
  let p := χ.conductor.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd := (Nat.minFac_dvd χ.conductor).trans χ.conductor_dvd_level
  exact (hrough p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩)).trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) (Nat.minFac_dvd _))

private theorem prime_multiple_mass (P D p : ℕ) (hP : 0<P) (hp : p.Prime) (hpp : P<p)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    (∑ d ∈ S.filter (fun d => p ∣ d), (1:ℝ)/d.totient) ≤ (harmonic D:ℝ)^2/P := by
  let A := S.filter (fun d => p ∣ d)
  have hinj : Set.InjOn (fun d : ℕ => d/p) A := by
    intro x hx y hy he
    change x/p=y/p at he
    calc x = x/p*p := (Nat.div_mul_cancel (mem_filter.mp hx).2).symm
         _ = y/p*p := by rw [he]
         _ = y := Nat.div_mul_cancel (mem_filter.mp hy).2
  have hsub : A.image (fun d => d/p) ⊆ Icc 1 D := by
    apply image_subset_iff.mpr
    intro d hd
    obtain ⟨hs',hdvd⟩ := mem_filter.mp hd
    obtain ⟨hd0,hD⟩ := mem_Icc.mp (hs hs')
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hp.pos,(Nat.div_le_self ..).trans hD⟩
  have hφ : P ≤ p.totient := by rw [Nat.totient_prime hp]; omega
  calc
    _ ≤ ∑ d ∈ A, (1/(P:ℝ))*(1/(d/p).totient) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hm,hdvd⟩ := mem_filter.mp hd
      have hd0 := (mem_Icc.mp (hs hm)).1
      have hk0 := Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hp.pos
      have hphi := (Nat.mul_le_mul_right (d/p).totient hφ).trans (Nat.totient_super_multiplicative p (d/p))
      rw [Nat.mul_div_cancel' hdvd] at hphi
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hP)
        (by exact_mod_cast Nat.totient_pos.mpr hk0)) (by exact_mod_cast hphi)
    _ = (1/(P:ℝ))*∑ k ∈ A.image (fun d => d/p), (1:ℝ)/k.totient := by rw [sum_image hinj,mul_sum]
    _ ≤ (1/(P:ℝ))*(harmonic D:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_totient_reciprocal_le D)
    _ = _ := by ring

/-- Removing the coprimality indicator from the principal term costs one
reciprocal cutoff for each distinct prime factor of the argument. -/
theorem rough_principal_error {P D n : ℕ} (hP : 0<P) (hn : 0<n) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, w d/(d.totient:ℂ)) -
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤
      (n.primeFactors.card:ℝ)*(harmonic D:ℝ)^2/P := by
  let B := n.primeFactors.filter (fun p => P<p)
  have hterm (d : ℕ) (hd : d ∈ S) :
      ‖w d/(d.totient:ℂ) - (if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤
        ∑ p ∈ B, if p ∣ d then (1:ℝ)/d.totient else 0 := by
    by_cases hh : n.Coprime d
    · simp only [ite_eq_left hh,sub_self,norm_zero]
      exact sum_nonneg (fun p _ => by split_ifs <;> positivity)
    · obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have hm : p ∈ B := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩,
        hr d hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (hs hd)).1)⟩)⟩
      simp only [ite_eq_right hh,sub_zero,norm_div,Complex.norm_natCast]
      apply (div_le_div_of_nonneg_right (hw d hd) (Nat.cast_nonneg _)).trans
      simpa only [ite_eq_left hpd] using single_le_sum (s:=B)
        (f:=fun p => if p ∣ d then (1:ℝ)/d.totient else 0) (fun p _ => by split_ifs <;> positivity) hm
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ B, (harmonic D:ℝ)^2/P := by
      apply sum_le_sum
      intro p hp
      rw [←sum_filter]
      exact prime_multiple_mass P D p hP (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2 S hs
    _ = (B.card:ℝ)*((harmonic D:ℝ)^2/P) := by simp
    _ ≤ (n.primeFactors.card:ℝ)*((harmonic D:ℝ)^2/P) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) (by positivity)
    _ = _ := by ring

theorem triple_principal_error {P D lo hi y n : ℕ} (hP : 0<P) (hn : ChenSieve.triple lo hi y n)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d)
    (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, w d/(d.totient:ℂ)) -
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤ 3*(harmonic D:ℝ)^2/P := by
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,_,_,rfl⟩ := hn
  have hsub : (a*b*c).primeFactors ⊆ {a,b,c} := by
    intro p hp
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hprime.dvd_mul.mp hdvd with hp | hp
    · rcases hprime.dvd_mul.mp hp with hp | hp
      · simp [(Nat.prime_dvd_prime_iff_eq hprime ha).mp hp]
      · simp [(Nat.prime_dvd_prime_iff_eq hprime hb).mp hp]
    · simp [(Nat.prime_dvd_prime_iff_eq hprime hc).mp hp]
  have hcard : (a*b*c).primeFactors.card ≤ 3 := calc
    _ ≤ ({a,b,c} : Finset ℕ).card := card_le_card hsub
    _ ≤ _ := by
      have h₁ := card_insert_le a ({b,c}:Finset ℕ)
      have h₂ := card_insert_le b ({c}:Finset ℕ)
      simp only [card_singleton] at h₂
      omega
  apply (rough_principal_error hP (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) S hs hr w hw).trans
  gcongr
  exact_mod_cast hcard

private theorem rough_residue_split {P d : ℕ} (hP : 0<P) (hd : 0<d) (hr : roughModulus P d)
    (r k : ℕ) (hunit : r.Coprime d) :
    (if Nat.ModEq d r k then (1:ℂ) else 0) =
      (if k.Coprime d then (d.totient:ℂ)⁻¹ else 0) +
        residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r k := by
  let : NeZero d := ⟨hd.ne'⟩
  have hset : (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P < χ.conductor) =
      univ.erase (1 : DirichletCharacter ℂ d) := by
    ext χ
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    by_cases hχ : χ=1
    · subst χ
      simp only [DirichletCharacter.conductor_one,ne_self_iff_false,iff_false]
      omega
    · exact ⟨fun _ => hχ,fun _ => nonprincipal_conductor_large hd hr hχ⟩
  have hu : IsUnit (r:ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hunit
  have hu' : IsUnit ((r:ZMod d)⁻¹) := by
    obtain ⟨v,hv⟩ := hu
    rw [←hv,ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [←full_residue_projection hd r k hunit,hset,residueProjection,residueProjection,
    ←sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ d)),mul_add,MulChar.one_apply hu',one_mul]
  by_cases hk : k.Coprime d
  · rw [ite_eq_left hk,MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hk),mul_one,add_comm]
  · rw [ite_eq_right hk,(1 : DirichletCharacter ℂ d).map_nonunit (fun h => hk ((ZMod.isUnit_iff_coprime ..).mp h)),
      mul_zero,add_zero,zero_add]

/-- Pointwise comparison with the constant principal density for the complete
rough-divisor progression weight at a genuine three-prime product. -/
theorem triple_rough_progressions {P D lo hi y n : ℕ} (hP : 0<P) (hn : ChenSieve.triple lo hi y n)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d)
    (r : ℕ) (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, if Nat.ModEq d r n then w d else 0) -
        (∑ d ∈ S, w d/(d.totient:ℂ)) -
        (∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r n)‖ ≤ 3*(harmonic D:ℝ)^2/P := by
  have he : (∑ d ∈ S, if Nat.ModEq d r n then w d else 0) =
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0) +
      ∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r n := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hh := congrArg (fun z : ℂ => w d*z) (rough_residue_split hP (mem_Icc.mp (hs hd)).1 (hr d hd) r n (hu d hd))
    simpa only [mul_ite,mul_one,mul_zero,mul_add,div_eq_mul_inv] using hh
  rw [he,add_sub_right_comm,add_sub_cancel_right,norm_sub_rev]
  exact triple_principal_error hP hn S hs hr w hw

private theorem dyadic_projection (P d J r k : ℕ) :
    residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.conductor ∈ Ioc P (P*2^J))) r k =
    ∑ i ∈ range J, residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.conductor ∈ Ioc (P*2^i) (2*(P*2^i)))) r k := by
  induction J with
  | zero => simp [residueProjection]
  | succ i ih =>
    rw [sum_range_succ,←ih]
    let R := P*2^i
    let t := fun u v : ℕ => (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∈ Ioc u v)
    have hle : P ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
    have hpow : P*2^(i+1)=2*R := by dsimp [R]; rw [pow_succ]; ring
    have he : t P (2*R) = t P R ∪ t R (2*R) := by
      ext χ
      simp only [t,mem_union,mem_filter,mem_univ,true_and,mem_Ioc]
      omega
    have hd : Disjoint (t P R) (t R (2*R)) := by
      apply disjoint_left.mpr
      intro χ hχ hχ'
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hχ).2).2) (mem_Ioc.mp (mem_filter.mp hχ').2).1
    change residueProjection (t P (P*2^(i+1))) r k = residueProjection (t P R) r k + residueProjection (t R (2*R)) r k
    rw [hpow,he,residueProjection,sum_union hd,mul_add]
    rfl

private theorem all_conductor_bands {Q P J r k : ℕ} (hQ : Q ≤ P*2^J) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 Q) (w : ℕ → ℂ) :
    (∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => P < χ.conductor)) r k) =
      ∑ i ∈ range J, largeConductorWeight Q (P*2^i) r k (fun d => if d ∈ S then w d else 0) := by
  have he : (Icc 1 Q).filter (fun d => d ∈ S) = S := by ext d; exact mem_filter.trans ⟨And.right,fun hd => ⟨hs hd,hd⟩⟩
  simp only [largeConductorWeight,ite_mul,zero_mul,←sum_filter,he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd0,hdQ⟩ := mem_Icc.mp (hs hd)
  have hset : (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P < χ.conductor) =
      univ.filter (fun χ => χ.conductor ∈ Ioc P (P*2^J)) := by
    ext χ
    have hle := (Nat.le_of_dvd hd0 χ.conductor_dvd_level).trans (hdQ.trans hQ)
    simp only [mem_filter,mem_univ,true_and,mem_Ioc,hle,and_true]
  rw [hset,dyadic_projection,mul_sum]

private theorem block_triples (X lo hi y L U V W : ℕ) :
    tripleValues X lo hi y L U V W ⊆ (Icc 1 X).filter (ChenSieve.triple lo hi y) := by
  intro k hk
  obtain ⟨⟨c,m⟩,h,rfl⟩ := mem_image.mp hk
  obtain ⟨hrow,hc,hbc,hsize⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hlo,hhi,hab,hy⟩ := (mem_filter.mp (mem_product.mp hrow).2).2
  have hm : m.minFac*largerFactor m=m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hp : 0 < m := (Nat.mul_pos ha.pos hb.pos).trans_eq hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hc.pos hp,hsize⟩,m.minFac,largerFactor m,c,
    ha,hb,hc,hlo,hhi,hab,hy,hbc,by dsimp only; rw [hm,mul_comm]⟩

/-- For rough sieve divisors the entire long progression weight may be replaced
on a rational major arc by its constant density on a block of actual triples. -/
theorem triple_major_rough_comparison (Q P J j X lo hi y L U V W r s : ℕ) (hP : 0<P)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 Q) (hrough : ∀ d ∈ S, roughModulus P d)
    (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1)
    (hs0 : 0<s) (hslo : s ≤ lo) (a : ℤ) (θ Y : ℝ) (hY : 0<Y) (hr : Y ≤ P)
    (hQ : Q ≤ P*2^J) (hQX : ((P*2^J:ℕ):ℝ)*Y ≤ Real.sqrt X) (hj : U+1 ≤ 2^j)
    (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X) :
    let H := (harmonic ((2*(P*2^J))^2):ℝ)
    let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
    ‖∑ k ∈ tripleValues X lo hi y L U V W, e k *
      ((∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - (∑ d ∈ S, w d/(d.totient:ℂ)))‖ ≤
      (X:ℝ)*(3*(harmonic Q:ℝ)^2/P) +
      (J:ℝ)*((s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y)))) := by
  dsimp only
  let A := tripleValues X lo hi y L U V W
  let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
  let w' := fun d : ℕ => if d ∈ S then w d else 0
  let F := fun k : ℕ => (∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - ∑ d ∈ S, w d/(d.totient:ℂ)
  let G := fun i k : ℕ => largeConductorWeight Q (P*2^i) r k w'
  let D := 3*(harmonic Q:ℝ)^2/P
  let H := (harmonic ((2*(P*2^J))^2):ℝ)
  let C := (s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y)))
  have hE (k : ℕ) (hk : k ∈ A) : ‖F k-∑ i ∈ range J, G i k‖ ≤ D := by
    have ht := (mem_filter.mp (block_triples X lo hi y L U V W hk)).2
    have h := triple_rough_progressions hP ht S hs hrough r hu w hw
    rw [all_conductor_bands (r:=r) (k:=k) hQ S hs w] at h
    exact h
  have hcard : A.card ≤ X := by
    have h := (block_triples X lo hi y L U V W).trans (filter_subset ..)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsmall : ‖∑ k ∈ A, e k*(F k-∑ i ∈ range J, G i k)‖ ≤ X*D := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _k ∈ A, D := sum_le_sum (fun k hk => by rw [norm_mul,show ‖e k‖=1 from OAI.Problem337.RealPhase.norm_phase _,one_mul]; exact hE k hk)
      _ = (A.card:ℝ)*D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD
  have hw' (d : ℕ) (_ : d ∈ Icc 1 Q) : ‖w' d‖ ≤ 1 := by
    by_cases h : d ∈ S <;> simp [w',h,hw]
  have hbig (i : ℕ) (hi' : i ∈ range J) : ‖∑ k ∈ A, e k*G i k‖ ≤ C := by
    have hiJ := (mem_range.mp hi').le
    have hle : P*2^i ≤ P*2^J := by gcongr
    have hlo' := Nat.le_mul_of_pos_right P (by positivity : 0<2^i)
    have hR : 0<P*2^i := by positivity
    have hh := triple_rational_major_arc Q (P*2^i) j X lo hi y L U V W r s hs0 hslo a θ hR hj Y hY
      hMN hM hN (hr.trans (by exact_mod_cast hlo'))
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hY.le).trans hQX) w' hw'
    have hH : (harmonic ((2*(P*2^i))^2):ℝ) ≤ H :=
      OAI.Problem337.DivisorSquareMean.real_harmonic_mono (by gcongr)
    apply hh.trans
    dsimp only [C]
    gcongr
  change ‖∑ k ∈ A, e k*F k‖ ≤ (X:ℝ)*D+(J:ℝ)*C
  have he : (∑ k ∈ A, e k*F k) =
      (∑ k ∈ A, e k*(F k-∑ i ∈ range J,G i k)) + ∑ i ∈ range J,∑ k ∈ A,e k*G i k := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [←mul_sum,←mul_add,sub_add_cancel]
  rw [he]
  apply (norm_add_le ..).trans (add_le_add hsmall ((norm_sum_le ..).trans ?_))
  calc
    _ ≤ ∑ _i ∈ range J, C := sum_le_sum hbig
    _ = _ := by simp

/-- Major-arc comparison for the complete switched triple and all rough sieve
divisors through Q, including the principal density and all conductor blocks. -/
theorem full_triple_major_rough (Q P J j X lo hi y r s : ℕ) (hP : 0 < P)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 Q) (hrough : ∀ d ∈ S, roughModulus P d)
    (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1)
    (hs0 : 0 < s) (hslo : s ≤ lo) (a : ℤ) (θ Y : ℝ) (hY : 0 < Y) (hr : Y ≤ P)
    (hQ : Q ≤ P*2^J) (hQX : ((P*2^J:ℕ):ℝ)*Y ≤ Real.sqrt X) (hj : X+1 ≤ 2^j)
    (hcut : Y^2 ≤ (lo+1:ℕ)) (hloX : lo+1 ≤ X) :
    let H := (harmonic ((2*(P*2^J))^2):ℝ)
    let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
    ‖∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), e k *
      ((∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - (∑ d ∈ S, w d/(d.totient:ℂ)))‖ ≤
      ((Nat.log 2 X+1:ℕ):ℝ) * ((X:ℝ)*(3*(harmonic Q:ℝ)^2/P) +
      (J:ℝ)*((s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y))))) := by
  dsimp only
  rw [triple_shell_sum]
  apply (norm_sum_le ..).trans
  rw [←show ∀ x : ℝ, (∑ _i ∈ range (Nat.log 2 X+1), x) = ((Nat.log 2 X+1:ℕ):ℝ)*x from by intro x; simp]
  apply sum_le_sum
  intro i hi'
  let U := min (2^(i+1)-1) (X/(lo+1))
  let W := min (X/2^i) (X/(lo+1))
  have hX : 0 < X := by omega
  have hiLog : i ≤ Nat.log 2 X := Nat.le_of_lt_succ (mem_range.mp hi')
  have hp : 2^i ≤ X := (Nat.pow_le_pow_right (by decide : 0<2) hiLog).trans (Nat.pow_log_le_self _ hX.ne')
  have hu' : U ≤ X/(lo+1) := min_le_right ..
  have hw' : W ≤ X/(lo+1) := min_le_right ..
  have hUx : U ≤ X := hu'.trans (Nat.div_le_self ..)
  have hD (K : ℕ) (hK : K ≤ X/(lo+1)) : ((K+1:ℕ):ℝ)*Y^2 ≤ 4*X := by
    have hh : K*(lo+1) ≤ X := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mp hK
    have hn : (K+1)*(lo+1) ≤ 4*X := by rw [Nat.add_mul,one_mul]; omega
    exact (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α:=ℝ) (K+1))).trans (by exact_mod_cast hn)
  have hprod : (W+1)*(U+1) ≤ 4*X := by
    have h₁ : U ≤ 2^(i+1)-1 := min_le_left ..
    have h₂ : W ≤ X/2^i := min_le_left ..
    have hpow : 0 < 2^(i+1) := by positivity
    have hx : U+1 ≤ 2^(i+1) := by omega
    have h₃ : U+1 ≤ 2*2^i := hx.trans_eq (by rw [pow_succ,Nat.mul_comm])
    have h₄ := (Nat.le_div_iff_mul_le (by positivity : 0<2^i)).mp h₂
    calc
      _ ≤ (W+1)*(2*2^i) := Nat.mul_le_mul_left _ h₃
      _ = 2*(W*2^i)+2*(2^i) := by ring
      _ ≤ _ := by omega
  exact triple_major_rough_comparison Q P J j X lo hi y (2^i) U 1 W r s hP S hs hrough hu w hw
    hs0 hslo a θ Y hY hr hQ hQX ((Nat.succ_le_succ hUx).trans hj)
    (by exact_mod_cast hprod) (hD W hw') (hD U hu')

end ConductorArcs

namespace LongDivisors
open Finset OAI.Problem337 OAI.LargePrimeGaps
open OAI.Problem337.RationalPhaseSpacing

def progressionSum (X i d : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ (range (X/i+1)).filter (fun j => d ∣ i*j+2), RealPhase.phase (θ*(i*j:ℕ))

private theorem progression_bound (X i d : ℕ) (hi : 0 < i) (hd : 0 < d)
    (hod : ¬2 ∣ d) (hlevel : i*d ≤ X) (θ : ℝ) :
    ‖progressionSum X i d θ‖ ≤ truncatedInv (((2*X:ℕ):ℝ)/(i*d:ℕ)) (intDistance (θ*(i*d:ℕ))) := by
  let s := (range (X/i+1)).filter (fun j => d ∣ i*j+2)
  have h0 := truncatedInv_nonneg (by positivity : 0 ≤ ((2*X:ℕ):ℝ)/(i*d:ℕ)) (intDistance_nonneg (θ*(i*d:ℕ)))
  by_cases hs : s.Nonempty
  · obtain ⟨v,hv⟩ := hs
    obtain ⟨hvX,hvD⟩ := mem_filter.mp hv
    have hgv : i.gcd d ∣ i*v := (Nat.gcd_dvd_left i d).trans (dvd_mul_right _ _)
    have hg2 : i.gcd d ∣ 2 := (Nat.dvd_add_right hgv).mp ((Nat.gcd_dvd_right i d).trans hvD)
    have hic : i.Coprime d := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h | h
      · exact h
      · exact False.elim (hod (h ▸ Nat.gcd_dvd_right i d))
    let r := Nat.mod v d
    have hr : r<d := Nat.mod_lt _ hd
    have hrv : r ≤ X/i := (Nat.mod_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hvX))
    have hres (j : ℕ) : d ∣ i*j+2 ↔ Nat.mod j d = r := by
      constructor
      · intro hj
        have hm := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr hvD).symm
        exact Nat.ModEq.cancel_left_of_coprime hic.symm (hm.add_right_cancel' 2)
      · intro hj
        have hm : Nat.ModEq d j v := hj
        exact Nat.modEq_zero_iff_dvd.mp (((hm.mul_left i).add_right 2).trans (Nat.modEq_zero_iff_dvd.mpr hvD))
    let K := (X/i-r)/d+1
    have he : s = (range K).image (fun t => r+d*t) := by
      ext j
      constructor
      · intro hj
        obtain ⟨hjX,hjD⟩ := mem_filter.mp hj
        have hmod := (hres j).mp hjD
        have hsplit : r+d*(j/d)=j := by rw [←hmod]; exact Nat.mod_add_div _ _
        have hsub : d*(j/d) ≤ X/i-r := by have hx := mem_range.mp hjX; omega
        have hK : j/d ≤ (X/i-r)/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
        exact mem_image.mpr ⟨j/d,mem_range.mpr (Nat.lt_succ_of_le hK),hsplit⟩
      · intro hj
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
        have hh : t ≤ (X/i-r)/d := Nat.le_of_lt_succ (mem_range.mp ht)
        have hsub := (Nat.le_div_iff_mul_le hd).mp hh
        rw [mul_comm t d] at hsub
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), (hres _).mpr ?_⟩
        exact (Nat.add_mul_mod_self_left r d t).trans (Nat.mod_eq_of_lt hr)
    have hinj : Function.Injective (fun t : ℕ => r+d*t) := by
      intro v w heq
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)
    have heq : progressionSum X i d θ =
        ∑ j ∈ range K, RealPhase.phase ((θ*(i*d:ℕ))*(0+(j:ℝ))+θ*(i*r:ℕ)) := by
      change (∑ j ∈ s, _) = _
      rw [he,sum_image hinj.injOn]
      apply sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    have hK : (K:ℝ) ≤ ((2*X:ℕ):ℝ)/(i*d:ℕ) := by
      have hstep : K ≤ X/(i*d)+1 := Nat.succ_le_succ (by
        rw [←Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.sub_le ..))
      have hlen : X/(i*d)+1 ≤ (2*X)/(i*d) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos hi hd)).mpr
        rw [Nat.add_mul,one_mul]
        have := Nat.div_mul_le_self X (i*d)
        omega
      exact (by exact_mod_cast hstep.trans hlen : (K:ℝ) ≤ ((2*X/(i*d):ℕ):ℝ)).trans Nat.cast_div_le
    rw [heq]
    exact (RealPhase.norm_sum_shift_phase_le_envelope _ _ 0 K).trans
      (RealTypeI.geometric_envelope_le_truncated_real _ _ _ hK)
  · have he := not_nonempty_iff_eq_empty.mp hs
    change ‖∑ j ∈ s, _‖ ≤ _
    simpa only [he,sum_empty,norm_zero] using h0

/-- Here the inner variable ranges over the actual shifted residue class.
The level bounds the product of the inner prime-sum factor and the sieve divisor. -/
def typeISum (X A : ℕ) (w : ℕ → ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ l ∈ Ioc 0 A, ∑ d ∈ l.divisors.filter (fun d => ¬2 ∣ d),
    w (l/d) d * progressionSum X (l/d) d θ

theorem typeI_minor (X A : ℕ) (hA : A ≤ X) (w : ℕ → ℕ → ℂ) (hw : ∀ i d, ‖w i d‖ ≤ 1)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖typeISum X A w θ‖^2 ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*RealTypeI.hyperbolicCost (2*X) A q := by
  let cap := fun l : ℕ => ((2*X:ℕ):ℝ)/l
  let g := fun l : ℕ => truncatedInv (cap l) (intDistance (θ*l))
  have hg (l : ℕ) : 0 ≤ g l := truncatedInv_nonneg (by dsimp [cap]; positivity) (intDistance_nonneg _)
  have hnorm : ‖typeISum X A w θ‖ ≤ ∑ l ∈ Ioc 0 A, (l.divisors.card:ℝ)*g l := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro l hl
    have hlp := (mem_Ioc.mp hl).1
    have hlX := (mem_Ioc.mp hl).2.trans hA
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _d ∈ l.divisors.filter (fun d => ¬2 ∣ d), g l := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdv,hod⟩ := mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdv).1
        have hd0 := Nat.pos_of_dvd_of_pos hdvd hlp
        have hi := Nat.div_pos (Nat.le_of_dvd hlp hdvd) hd0
        have he := Nat.div_mul_cancel hdvd
        have hbound := progression_bound X (l/d) d hi hd0 hod (he.le.trans hlX) θ
        rw [he] at hbound
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hw (l/d) d) hbound (norm_nonneg _) zero_le_one
      _ ≤ ∑ _d ∈ l.divisors, g l :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hg l)
      _ = _ := by simp
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Ioc 0 A)
    (r:=fun l : ℕ => (l.divisors.card:ℝ)*g l) (f:=fun l => (l.divisors.card:ℝ)^2*cap l) (g:=g)
    (fun l _ => mul_nonneg (sq_nonneg _) (by dsimp [cap]; positivity)) (fun l _ => hg l) (by
      intro l _
      have h := mul_le_mul_of_nonneg_right (truncatedInv_le_cap (cap l) (intDistance (θ*l))) (hg l)
      rw [mul_pow,pow_two (g l),mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hweight : (∑ l ∈ Ioc 0 A, (l.divisors.card:ℝ)^2*cap l) ≤ 2*(X:ℝ)*(harmonic A:ℝ)^4 := by
    have he : Ioc 0 A = Icc 1 A := by ext l; simp only [mem_Icc,mem_Ioc]; omega
    rw [he]
    calc
      _ ≤ (2*(X:ℝ))*∑ l ∈ Icc 1 A, (divisorMultiplicity 4 l:ℝ)/l := by
        rw [mul_sum]
        apply sum_le_sum
        intro l _
        have hl : (l.divisors.card:ℝ)^2 ≤ (divisorMultiplicity 4 l:ℝ) := by
          exact_mod_cast DivisorSquareMean.card_divisors_sq_le_zeta_four l
        calc
          _ ≤ (divisorMultiplicity 4 l:ℝ)*cap l :=
            mul_le_mul_of_nonneg_right hl (by dsimp [cap]; positivity)
          _ = _ := by dsimp [cap]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisorMultiplicity_reciprocal_le ..) (by positivity)
  have hcost := VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq hcop happrox (2*X) A
  push_cast at hcost ⊢
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hcs.trans ?_)
  exact mul_le_mul hweight (by simpa only [g,cap,Nat.cast_mul,Nat.cast_ofNat] using hcost)
    (sum_nonneg (fun l _ => hg l)) (by positivity)

theorem typeI_minor_saving (X A : ℕ) (hX : 0 < X) (hA : A ≤ X) (w : ℕ → ℕ → ℂ)
    (hw : ∀ i d, ‖w i d‖ ≤ 1) (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (Y : ℝ) (hY : 1 ≤ Y) (hleft : Y ≤ q) (hright : (q:ℝ) ≤ X/Y) (hlevel : (A:ℝ) ≤ X/Y) :
    ‖typeISum X A w θ‖^2 ≤ 64*(X:ℝ)^2*(harmonic A:ℝ)^4*(1+Real.log (4*(X:ℝ)))/Y := by
  have hY0 : 0<Y := by linarith
  have hqX : q ≤ X := by
    exact_mod_cast hright.trans (div_le_self (Nat.cast_nonneg X) hY)
  have hc := VaughanHyperbolic.hyperbolicCost_min_le (2*X) A q (by omega) hq (by omega)
  rw [min_eq_left (by omega : A ≤ 2*X)] at hc
  push_cast at hc
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 ≤ 1+Real.log (4*(X:ℝ)) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 4*X by linarith)]
  have hdiv : 2*(X:ℝ)/q ≤ 2*((X:ℝ)/Y) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hY0 hleft
  rw [show 2*(2*(X:ℝ)) = 4*X by ring] at hc
  apply (typeI_minor X A hA w hw θ a q hq hcop happrox).trans
  calc
    _ ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*
        (8*(2*(X:ℝ)/q+A+q)*(1+Real.log (4*(X:ℝ)))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*(8*(4*((X:ℝ)/Y))*(1+Real.log (4*(X:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hlog
      linarith
    _ = _ := by ring

end LongDivisors

end

end Conjectures.Goldbach.ChenCubicResidueSummands
