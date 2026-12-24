# Packing when either graph is a star forest

`OreSeveralStars.eitherStarForest` proves the strict Ore-product criterion for a star forest and an arbitrary graph on the same finite vertex set. A star forest here allows matching edges and isolated vertices.

Let (G) be the star forest and (H) the other graph. Write (s) for the number of vertices of (G) of degree at least two, and (E) for the sum of their degrees minus one per vertex. The neighborhoods of these (s) vertices are disjoint and every neighbor is a leaf. Thus (E+2sle n). The proof also checks (Ele s(Delta(G)-1)) and (Delta(G)+1leTheta(G)) when (G) has an edge. If (Theta(H)<2s), the first estimate gives (E+Theta(H)<n). Otherwise the other estimates and the strict product give the same inequality. The earlier swapping lemma applies in both cases.

The replay uses two three-leaf stars and an isolated vertex on one side and a four-vertex path with five isolated vertices on the other. Both Ore degrees are four, and the mixed sufficient condition has left side 20 for nine vertices. The replay checks a packing for this pair.

Run with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Save the unedited `PackingProgress.lean` and `OreBridge.lean` from [issue 2](https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/2) and `Stars.lean` from [AlyciaBHZ’s earlier certificate](https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/issues/3#issuecomment-8018831781). Set `LEAN_PATH` for the pinned Mathlib environment, then run from this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
cp ../../lean/targets/proposition/Target.lean Target.lean
for module in Target PackingProgress OreBridge Stars SeveralStars; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
leanchecker --verbose SeveralStars
python3 replay.py
```

The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. The general two-graph conjecture remains open. [Frozen target](https://github.com/lean4human/L4H-20261223-062537-37FE-KostochkaYuSymmetricOrePacking/blob/9b5d69dc6c6ed0a0b226e3b0249dd9e19463dc15/lean/targets/proposition/Target.lean)

The new Lean proof and replay were prepared and checked with Codex (GPT-6). The original contributions in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
