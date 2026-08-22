# Smooth Carathéodory–Loewner counterexamples



This repository packages a disproof of the smooth Loewner and Carathéodory conjectures that is being added to the [formal-conjecture repo](https://github.com/google-deepmind/formal-conjectures)
for Comparator.

The formalisation proves that Alpöge's construction gives a smooth function whose trace-free
Hessian has an isolated zero of winding number three, and a smooth convex sphere with exactly one
umbilic. These results disprove the smooth Loewner and Carathéodory conjectures, respectively.
`Solution.lean` contains the proof as a single module depending only on `Mathlib`.
