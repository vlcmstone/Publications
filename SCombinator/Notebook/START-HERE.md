# S Combinator Explorer

Extract the entire ZIP into an empty folder. Open **S-Combinator-Demonstration.nb** in a Wolfram notebook front end with a local Wolfram Language 15 kernel. Start a fresh kernel. Evaluate the first two input cells in order with Shift+Enter. The first loads definitions from this folder. The second opens the controls. Opening the document alone runs nothing.

1. In **One rule**, compare the two trees. Each 0 denotes S. A pair denotes application.
2. In **Live seed**, select Scan, enter 110 and press **Build / reset**, then **+1** or **+16**. Send the bits to **Parity only**. Build again for 111 and 100. A finite prefix cannot establish divergence.
3. For the **binary interpreter**, choose **Before send** and press **Run to cut**. Repeat for **Send** and **File halt**. These counts refer to moves of a binary machine.
4. **Records** and **Progressive** inspect saved evidence. The interactive notebook does not recompute the long S runs. Compare the two orders under **Live S reduction** to test a small square of independent contractions.

With a command-line installation, run `wolframscript -local -file Check.wls` from this folder to check the computations without the graphical front end. No network resources or additional research files are required by the demonstration.

## Further reading

ReadersGuide.md, FORMAL-SCOPE.md and S-Combinator-Reproduction.md are included for reference. Paths *inside those guides* refer to the root of the complete S-Combinator-Verification.zip archive. Extract that archive separately for the formal sources, full checks and experiments. The guided notebook runs on its own.
