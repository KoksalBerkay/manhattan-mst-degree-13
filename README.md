# Degree thirteen in three-dimensional Manhattan minimum spanning trees

Köksal Berkay Denktaş · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

Every nonempty finite set of points in three-dimensional Manhattan space admits a minimum spanning tree of maximum degree at most thirteen. An example of Robins and Salowe forces degree thirteen, so the bound is sharp. The new upper bound comes from a packing argument on the unit octahedron and answers their [13–14 question](https://doi.org/10.1007/BF02570700).

[Manuscript PDF](paper/Denktas%20-%20Degree%20thirteen%20in%20three-dimensional%20Manhattan%20minimum%20spanning%20trees.pdf) · [LaTeX source](paper/paper.tex) · [Citation](CITATION.cff)

Preprint DOI: [10.5281/zenodo.25345260](https://doi.org/10.5281/zenodo.25345260).

## Verify the proof

The project pins Lean 4.36.0 and the corresponding Mathlib revision. From this directory, with Elan installed, run

    lake exe cache get
    ./check.sh

[Octahedron.lean](Octahedron.lean) proves the exact packing bound using a finite cube certificate. [Perturb.lean](Perturb.lean), [TreeBridge.lean](TreeBridge.lean) and [MST.lean](MST.lean) prove the spanning-tree upper bound. [Witness.lean](Witness.lean) proves the sharp example and states the combined result as `ManhattanMST.manhattan_mst_exact`. [VERIFICATION.txt](VERIFICATION.txt) records the transitive axiom audit.

To recompute the cube certificate independently, run `python3 scripts/cube_witnesses.py --check` with Python 3.10 or later. The LaTeX manuscript uses an argument by perfect matchings for the corresponding cycle lemma. To compile it, run `pdflatex paper.tex` twice from the `paper/` directory.

## License

[Creative Commons Attribution 4.0 International](LICENSE).
