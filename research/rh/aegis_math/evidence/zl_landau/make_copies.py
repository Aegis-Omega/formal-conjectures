import re, sys, hashlib
src, dst = sys.argv[1], sys.argv[2]
Q = src + '/FormalConjecturesUtil/AegisQ20/'
OLDNOTE = """/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/
"""
def note(name, extra):
    sha = hashlib.sha256(open(Q + name + '.lean', 'rb').read()).hexdigest()
    return ("/-\nCopy of FormalConjecturesUtil/AegisQ20/" + name + ".lean (sha256\n" + sha +
            ")\nfor the Landau end over the ZL definitions (HANDOFF §5 Q18).\n"
            "Changes, made by a script: namespace AegisOmega.Discrete renamed AegisOmega.DiscreteZL;"
            "\nno `module` keyword, plain imports;" + extra + "\nNo other line of a proof changed.\n-/\n")
RENAMES = [('entireL', 'entL'), ('logDerivMean', 'Gq'), ('lambdaKResidueClass', 'lamK'),
           ('lambdaKSum', 'lamSum'), ('primeRemainder', 'primeRem')]
DEFS = ("\nthe Alpöge definitions replaced by the ZL ones of the same body (entireL → entL,"
        "\nlogDerivMean → Gq, lambdaKResidueClass → lamK, lambdaKSum → lamSum, primeRemainder →"
        "\nprimeRem; quadTwist is ZL's), and `open New` by the ZL namespace and AegisLandauZLShimV1;")
def convert(name, out, imports, extra='', renames=True):
    s = open(Q + name + '.lean').read()
    assert s.count(OLDNOTE) == 1
    s = s.replace(OLDNOTE, '@@NOTE@@\n')
    assert s.count('\nmodule\n') == 1 and s.count('\n@[expose] public section\n') == 1
    s = s.replace('\nmodule\n', '\n').replace('\n@[expose] public section\n', '\n')
    for old, new in imports:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    s = re.sub(r'AegisOmega\.Discrete\b', 'AegisOmega.DiscreteZL', s)
    if renames:
        for old, new in RENAMES:
            s = re.sub(r'(?<![A-Za-z0-9_.])' + old + r"(?![A-Za-z0-9_'])", new, s)
        s = re.sub(r'\bopen New(?=\s)', 'open AegisOmega.GqAnalytic AegisOmega.ZLShim', s)
        s = re.sub(r'\bNew\.(?=[a-z])', 'AegisOmega.ZLShim.', s)
    assert 'public import' not in s
    s = s.replace('@@NOTE@@\n', note(name, extra))
    open(dst + '/' + out + '.lean', 'w').write(s)
    return s
convert('AegisDiscreteV1', 'AegisDiscreteZLV1', [('public import Mathlib', 'import Mathlib')],
        renames=False)
convert('AegisObstructionV1', 'AegisObstructionZLV1',
        [('public import FormalConjecturesUtil.AegisQ20.AegisDiscreteV1\n'
          'public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeError\n',
          'import AegisDiscreteZLV1\nimport AegisLandauZLShimV1\n'),
         ("Levent Alpöge, readable edition by Anthropic, `New.Reduction.Zeros.PrimeError`.",
          "Levent Alpöge, readable edition by Anthropic, `New.Reduction.Zeros.PrimeError`;\n"
          "in this copy from the ZL lane through `AegisLandauZLShimV1`.")], DEFS)
m = convert('AegisMeshV1', 'AegisMeshZLV1',
        [('public import FormalConjecturesUtil.AegisQ20.AegisObstructionV1\n'
          'public import FormalConjecturesUtil.AegisQ20.Lib.Analytic.QuadraticTwist\n',
          'import AegisObstructionZLV1\n'),
         ("with unconditional twist selection from `Lib.Analytic.QuadraticTwist`.",
          "with twist selection; in this copy the twist selection of\n"
          "`Lib.Analytic.QuadraticTwist` is the hypothesis `TwistSelection`.")],
        DEFS + "\nthe twist selection taken as the hypothesis `TwistSelection` (the two facts about the prime"
        "\nthat zero_exclusion uses) of zero_exclusion and rh_of_samples.")
OLDZ = """theorem zero_exclusion (h : SampleInput) (s : ℂ) (hs : 1/2 < s.re) : riemannZeta s ≠ 0 := by
  by_cases h₁ : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h₁
  obtain ⟨β,hβ,hβs⟩ := exists_between hs
  have hβ' := hβs.trans (lt_of_not_ge h₁)
  have hunit : IsUnit (↑(9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  obtain ⟨d, hd, hclean⟩ := exists_entireL_quadTwist_ne_zero |s.im| hβ hunit
    (fun _ h' => residue_class (in_class h'))
"""
NEWZ = """/-- What `zero_exclusion` uses of the choice of the prime: for `1/2 < β < re s`, a prime `d` of
the class `9239` mod `18480` such that no twist `ξ (·/d)`, `ξ` mod `18480`, vanishes at a real point
right of `β` or at `s`. Alpöge et al. prove the whole box `β ≤ re`, `|im| ≤ H`
(`exists_entireL_quadTwist_ne_zero`, `Lib.Analytic.QuadraticTwist`); here it is a hypothesis. -/
def TwistSelection : Prop :=
  ∀ (s : ℂ) {β : ℝ}, 1/2 < β → β < s.re → ∃ d : Nat.Primes,
    ((d : ℕ) : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) ∧
    (∀ x : ℝ, β < x → ∀ ξ : DirichletCharacter ℂ 18480, entL (quadTwist ξ d) x ≠ 0) ∧
    ∀ ξ : DirichletCharacter ℂ 18480, entL (quadTwist ξ d) s ≠ 0

theorem zero_exclusion (hT : TwistSelection) (h : SampleInput) (s : ℂ) (hs : 1/2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h₁ : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h₁
  obtain ⟨β,hβ,hβs⟩ := exists_between hs
  have hβ' := hβs.trans (lt_of_not_ge h₁)
  obtain ⟨d, hd, hreal, hpoint⟩ := hT s hβ hβs
"""
OLDR = """theorem rh_of_samples (h : SampleInput) : _root_.RiemannHypothesis := by
  intro s hs htrivial hs1
  have hupper := zero_exclusion h
"""
NEWR = """theorem rh_of_samples (hT : TwistSelection) (h : SampleInput) : _root_.RiemannHypothesis := by
  intro s hs htrivial hs1
  have hupper := zero_exclusion hT h
"""
assert m.count(OLDZ) == 1 and m.count(OLDR) == 1, (m.count(OLDZ), m.count(OLDR))
OLDC = """    (fun x hx ψ => hclean ψ (x:ℂ) hx.le (by simp)) hβs
    (fun ψ => hclean ψ s hβs.le le_rfl) ?_
"""
NEWC = """    (fun x hx ψ => hreal x hx ψ) hβs
    (fun ψ => hpoint ψ) ?_
"""
assert m.count(OLDC) == 1
m = m.replace(OLDZ, NEWZ).replace(OLDR, NEWR).replace(OLDC, NEWC)
open(dst + '/AegisMeshZLV1.lean', 'w').write(m)
print('ok')
