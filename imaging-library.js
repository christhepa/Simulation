/* =========================================================================
   imaging-library.js — the EMR-Sim image library
   -------------------------------------------------------------------------
   This is the ONLY file you need to edit to add, swap, or assign images.
   It is a plain script (not JSON) on purpose: browsers allow a <script>
   file to load when EMR-Sim is opened straight from a folder, but block
   JSON files. Works the same on GitHub Pages.

   HOW IT WORKS
   1. Put image files in the  images/  folder next to EMR-Sim.html
      (JPEG or PNG, ~1600 px on the long side, under ~500 KB each,
      de-identified, no patient info burned in).
   2. Give each image an entry in IMAGING_LIBRARY below.
   3. Point a study at the image, in any of these places (first match wins):
        a. Facilitator Panel → stage → Imaging   (per stage, per patient)
        b. IMAGING_ASSIGNMENTS below             (per patient)
        c. the patient's case in app.js          (imagingFindings.<study>.images)
        d. IMAGING_DEFAULTS below                (every patient without one of the above)
   4. Refresh the browser. Results already shown to students keep the
      images they resulted with; new orders pick up your changes.

   TO SWAP AN IMAGE ON THE FLY: overwrite the file in images/ with a new one
   of the same name and refresh — nothing else to change.

   FILE NAMES: keep them neutral (cxr-0001.jpg, not cxr-rll-pneumonia.jpg).
   Students can see an image's URL, so a descriptive name gives the answer
   away. Put the meaning in "tags" instead.

   STUDY IDS (use these as keys in DEFAULTS / ASSIGNMENTS and in tags):
     cxr  ekg  ctHead  ctChestPE  ctAbdPelvis  usRuq  usAbd  usRenal  usDvt
     tte  kub  mriBrain  xrExtremity  usPelvis  usBreast

   EKGs need no image files: they are drawn by the EKG engine built into app.js and matched to
   each case. You can still assign a scanned EKG image here if you prefer —
   an assigned image replaces the generated tracing.
   ========================================================================= */

/* Each entry:
     "id": {
       src:    "images/file.jpg"  or a full https:// URL (local files are more reliable),
       label:  "PA view",                     shown under the thumbnail / in the viewer
       tags:   ["cxr", "chf", "abnormal"],    first tag should be the study id
       credit: "Source, license"              where the image came from (attribution)
     }
*/
window.IMAGING_LIBRARY = {

  /* ---- Examples — remove the  //  in front of a line once the file exists ----
  "cxr-0001": { src:"images/cxr-0001.jpg", label:"PA view",      tags:["cxr","normal"],              credit:"" },
  "cxr-0002": { src:"images/cxr-0002.jpg", label:"Lateral view", tags:["cxr","normal"],              credit:"" },
  "cxr-0003": { src:"images/cxr-0003.jpg", label:"PA view",      tags:["cxr","edema","chf"],         credit:"" },
  "ct-0001":  { src:"images/ct-0001.jpg",  label:"Axial, portal venous phase", tags:["ctAbdPelvis","appendicitis"], credit:"" },
  "us-0001":  { src:"images/us-0001.jpg",  label:"Gallbladder, long axis",     tags:["usRuq","cholecystitis"],      credit:"" },
  ---- end examples ---- */

  /* p01 Whitfield — CT through heart and upper abdomen, 16 axial images, top to bottom */
  "ct-0001": { src:"images/ct-0001.jpg", label:"Axial, image 1 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0002": { src:"images/ct-0002.jpg", label:"Axial, image 2 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0003": { src:"images/ct-0003.jpg", label:"Axial, image 3 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0004": { src:"images/ct-0004.jpg", label:"Axial, image 4 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0005": { src:"images/ct-0005.jpg", label:"Axial, image 5 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0006": { src:"images/ct-0006.jpg", label:"Axial, image 6 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0007": { src:"images/ct-0007.jpg", label:"Axial, image 7 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0008": { src:"images/ct-0008.jpg", label:"Axial, image 8 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0009": { src:"images/ct-0009.jpg", label:"Axial, image 9 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0010": { src:"images/ct-0010.jpg", label:"Axial, image 10 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0011": { src:"images/ct-0011.jpg", label:"Axial, image 11 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0012": { src:"images/ct-0012.jpg", label:"Axial, image 12 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0013": { src:"images/ct-0013.jpg", label:"Axial, image 13 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0014": { src:"images/ct-0014.jpg", label:"Axial, image 14 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0015": { src:"images/ct-0015.jpg", label:"Axial, image 15 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },
  "ct-0016": { src:"images/ct-0016.jpg", label:"Axial, image 16 of 16", tags:["ctAbdPelvis","axial","stack"], credit:"Case courtesy of Stefan Tigges, Radiopaedia.org, rID: 196733 (CC BY-NC-SA 3.0) https://radiopaedia.org/cases/196733" },

};

/* Default images for a study type, used for any patient who has no
   specific assignment (usually your "normal" image for that study). */
window.IMAGING_DEFAULTS = {
  // cxr: ["cxr-0001", "cxr-0002"],
};

/* Per-patient assignments: patient id → study id → image ids.
   Patient ids are p01, p02, … (shown in the Facilitator Panel header).
   An assignment can also replace the report text for that study:
     p03: { cxr: { images:["cxr-0005"], findings:"…", impression:"…" } }  */
window.IMAGING_ASSIGNMENTS = {
  // p01: { cxr: ["cxr-0003"] },
  p01: { ctAbdPelvis: ["ct-0001", "ct-0002", "ct-0003", "ct-0004", "ct-0005", "ct-0006", "ct-0007", "ct-0008", "ct-0009", "ct-0010", "ct-0011", "ct-0012", "ct-0013", "ct-0014", "ct-0015", "ct-0016"] },
};
