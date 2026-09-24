# Internal indexed Cohen graph and its countable generic instance

Date: 2026-09-24. Production `src/` is identical to the merged main tree.
The new proofs and their consumers remain under `research/forcing/active/`.

## Mathematical construction

For a particular host function f whose internal image on each ground set has
been constructed, the indexed name over A is `image(f,A) × W`, with every weight
in W. `InternalIndexedNames.WithImage` proves the exact membership equation,
entry theorem, hereditary name validity and support bound. It requests the
image of this one f, not images of arbitrary host functions. Its `Definable`
module discharges that request by the existing Collection-and-Separation
construction from an actual defining formula and uniqueness proof.

`DefinableGraphOperations.combine` proves that if f and g have unary defining
graphs and h has a binary defining graph, then x ↦ h(f(x),g(x)) has a defining
graph. The formula existentially binds the two intermediate values. The
substitution readings account for all variable positions, and functionality
follows from the three actual uniqueness proofs. No choice of witnesses from
truncations is used.

`InternalNamePairs` owns the previously constructed singleton and finite pair
names. A finite pair is the union of the ground pair of two spread sets. Its
binary graph says that an entry belongs exactly when it is a weighted pair with
one of the two children. The weights range over the fixed condition carrier;
Kuratowski-pair uniqueness connects the first-order relation to the actual name
entry constructor. Extensionality proves the graph's uniqueness. The diagonal
pair equals the singleton, allowing the binary graph composition to describe
the existing ordered name without changing its mathematical representation.
`K9.PairNames` reexports these operations and retains its existing semantic
proofs. Its legacy telescope still includes MemberImage for the wider semantic
infrastructure, but the standalone finite constructor does not.

`InternalCohenGraph.vertex-graph` composes the actual check graph, actual Cohen
real graph and finite pair graph to define

    α ↦ orderedNm (checkNm α) (real α).

The indexed construction above supplies the whole graph name on κ and its
support. `K9.GraphNames` uses it; `K9.GraphInjection` and `K10.BooleanGraph`
consume its proved membership and entry equations. The former arbitrary-function
`K9.IndexedNames` module remains available to its other callers, but no longer
constructs this Cohen graph.

## K11 generic specialization

`InternalCohenValues` builds the existing name-value structure using ordinary
Cohen operations and the name kernel, with no MemberImage input. Its graph-value
statement is the exact equation

    χ ∈[G] graphCode ↔ ∃ α ∈ κ, χ ≈[G] vertex(α).

Positivity of G suffices: the forward direction recovers an index from an active
entry; the backward direction uses any condition in G. It does not assume that
this structure already satisfies ZFC.

`K11.CountableGraph` constructs G and its genericity proof using the actual
carrier enumeration supplier, obtains positivity from genericity, and applies
the graph-value theorem. Its telescope has no supplied G or MemberImage. It
retains Families, equality-path realization, ground membership Accessibility,
PowerSet, LEM at ℓ, κ, w, and the external carrier enumeration with truncated
coverage. It does not assert the existence of an externally countable ground.

## Remaining obligations

This closes the actual indexed vertex image obligation identified in the
previous report. It does not close recursive name translations, the Boolean
atomic-value image construction, extension PowerSet/Separation/Collection/Choice,
checked-cardinal preservation, or the Boolean `inner-bot` argument. The general
K10 theorem and full K11 ordinary-model integration remain open. The current
standalone graph-value result is not yet a fully assumption-reduced proof that
the graph is an injection into the extension powerset.

## Toolchain and evidence

The first back merge is `d44e4c4d`, incorporating main `eeff0533`. During
validation, main advanced to `69114be2` with an Outcrop styling update only;
`6ac19883` incorporates that commit too. The final pinned Outcrop submodule is
`4b30033953c0522be92693837b51fea8aa1be025`. The second update changes no compiler
or mathematical source. Agda is 2.8.0 with cubical 0.9. Research still uses the verified historical production dependency
source, rather than rewriting it to match the current book.

The gate runner now uses the repository compiler and local Agda registry, counts
both `agda` and `outcrop-agda` processes, and writes new logs under ignored
`_build/forcing-validation/`. The 8 GiB heap and two-process ceiling are unchanged.
An initial draft had a layout parse error at a continued `private module` alias;
indenting the continuation past the `module` token resolved it. All mathematical
named checks succeeded without holes or changes to hypotheses.

Final regression results and source hashes are recorded in `VALIDATION.md` and
`indexed-graph-checks.json`. The older logs and `checks.json` retain their original
historical meaning.
