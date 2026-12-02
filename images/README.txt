EMR-Sim images folder
=====================

Put image files for EMR-Sim here, then list each one in imaging-library.js
(next to EMR-Sim.html). Refresh the browser after any change.

Guidelines
- Format: JPEG (radiographs, CT, MRI, ultrasound) or PNG. No DICOM.
- Size: about 1600 px on the long side, under ~500 KB each.
- De-identified only: crop or cover any name, MRN, date, or institution
  burned into the image.
- Neutral file names (cxr-0001.jpg, ct-0002.jpg). Students can see an
  image's URL, so put the diagnosis in the library "tags", not the file name.
- Record each image's source and license in the library "credit" field.
  Many teaching-image sites require attribution and restrict commercial use.

Swapping an image on the fly
- Replace a file here with a new one of the SAME name and refresh. Studies
  that have already resulted will also show the new picture, because the
  chart stores only the image's name.

EKGs
- No files needed. EKG tracings are generated inside EMR-Sim (app.js) and matched
  to each case. To use a scanned EKG instead, add it to the library and
  assign it to the "ekg" study.
